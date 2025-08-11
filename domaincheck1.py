from flask import Flask, request, render_template_string, session, redirect, url_for
import whois
from datetime import datetime
import ssl, socket
import requests
from bs4 import BeautifulSoup
import re
import certifi
import json
import time
from urllib.parse import urlparse
from collections import Counter
import heapq
import math
from nltk.corpus import stopwords
from nltk.tokenize import word_tokenize, sent_tokenize
import nltk
from google.oauth2 import service_account
from googleapiclient.discovery import build
import pandas as pd
from datetime import datetime, timedelta
import sqlite3
import os
from functools import wraps
from werkzeug.security import generate_password_hash, check_password_hash
import xml.etree.ElementTree as ET
import io
import base64
try:
    import qrcode  # type: ignore
    from qrcode.constants import ERROR_CORRECT_L, ERROR_CORRECT_M, ERROR_CORRECT_Q, ERROR_CORRECT_H  # type: ignore
    from PIL import Image  # type: ignore
except Exception:  # Libraries might not be installed; handled at runtime
    qrcode = None  # type: ignore
    Image = None  # type: ignore
try:
    from pyzbar.pyzbar import decode as qr_decode  # type: ignore
except Exception:
    qr_decode = None  # type: ignore

app = Flask(__name__)
app.secret_key = os.environ.get('SECRET_KEY', 'dev-secret-key')
app.config['MAX_CONTENT_LENGTH'] = 4 * 1024 * 1024  # 4 MB uploads for QR logos/images

# SQLite database path
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.path.join(BASE_DIR, 'seo_app.db')

# Database helpers
def init_db() -> None:
    with sqlite3.connect(DB_PATH) as conn:
        cur = conn.cursor()
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS users (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL,
                email TEXT NOT NULL UNIQUE,
                password_hash TEXT NOT NULL,
                is_admin INTEGER NOT NULL DEFAULT 0,
                status TEXT NOT NULL DEFAULT 'active',
                allowed_tools TEXT DEFAULT 'all',
                daily_limit INTEGER DEFAULT 50,
                weekly_limit INTEGER DEFAULT 300,
                monthly_limit INTEGER DEFAULT 1000,
                expiry_date TEXT,
                created_at TEXT NOT NULL
            )
            """
        )
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS search_logs (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id INTEGER NOT NULL,
                tool TEXT NOT NULL,
                input TEXT,
                result TEXT,
                created_at TEXT NOT NULL,
                FOREIGN KEY(user_id) REFERENCES users(id)
            )
            """
        )
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS contact_messages (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL,
                email TEXT NOT NULL,
                subject TEXT,
                message TEXT NOT NULL,
                created_at TEXT NOT NULL
            )
            """
        )
        
        # Create usage tracking table for daily/weekly/monthly limits
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS user_usage (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id INTEGER NOT NULL,
                date TEXT NOT NULL,
                daily_count INTEGER DEFAULT 0,
                weekly_count INTEGER DEFAULT 0,
                monthly_count INTEGER DEFAULT 0,
                FOREIGN KEY(user_id) REFERENCES users(id),
                UNIQUE(user_id, date)
            )
            """
        )
        
        conn.commit()
        
        # Handle schema migration for existing users table
        try:
            cur.execute("ALTER TABLE users ADD COLUMN status TEXT DEFAULT 'active'")
        except sqlite3.OperationalError:
            pass  # Column already exists
        
        try:
            cur.execute("ALTER TABLE users ADD COLUMN allowed_tools TEXT DEFAULT 'all'")
        except sqlite3.OperationalError:
            pass
            
        try:
            cur.execute("ALTER TABLE users ADD COLUMN daily_limit INTEGER DEFAULT 50")
        except sqlite3.OperationalError:
            pass
            
        try:
            cur.execute("ALTER TABLE users ADD COLUMN weekly_limit INTEGER DEFAULT 300")
        except sqlite3.OperationalError:
            pass
            
        try:
            cur.execute("ALTER TABLE users ADD COLUMN monthly_limit INTEGER DEFAULT 1000")
        except sqlite3.OperationalError:
            pass
            
        try:
            cur.execute("ALTER TABLE users ADD COLUMN expiry_date TEXT")
        except sqlite3.OperationalError:
            pass
            
        conn.commit()

        # Ensure at least one admin exists (default credentials)
        cur.execute("SELECT COUNT(*) FROM users WHERE is_admin=1")
        admin_exists = cur.fetchone()[0] > 0
        if not admin_exists:
            try:
                cur.execute(
                    "INSERT INTO users (name, email, password_hash, is_admin, created_at) VALUES (?, ?, ?, ?, ?)",
                    (
                        'Administrator',
                        'admin@example.com',
                        generate_password_hash('admin123'),
                        1,
                        datetime.utcnow().isoformat()
                    )
                )
                conn.commit()
            except sqlite3.IntegrityError:
                pass


def get_current_user():
    user_id = session.get('user_id')
    if not user_id:
        return None
    with sqlite3.connect(DB_PATH) as conn:
        conn.row_factory = sqlite3.Row
        cur = conn.cursor()
        cur.execute(
            "SELECT id, name, email, is_admin, status, allowed_tools, daily_limit, weekly_limit, monthly_limit, expiry_date, created_at FROM users WHERE id = ?", 
            (user_id,)
        )
        row = cur.fetchone()
        return dict(row) if row else None


def login_required(view_func):
    @wraps(view_func)
    def wrapper(*args, **kwargs):
        if not session.get('user_id'):
            next_url = request.path
            return redirect(url_for('login', next=next_url))
        return view_func(*args, **kwargs)
    return wrapper


def admin_required(view_func):
    @wraps(view_func)
    def wrapper(*args, **kwargs):
        if not session.get('user_id'):
            return redirect(url_for('login', next=request.path))
        if not session.get('is_admin'):
            return redirect(url_for('home'))
        return view_func(*args, **kwargs)
    return wrapper


def log_search(tool: str, input_text: str = '', result_summary: str = '') -> None:
    if not session.get('user_id'):
        return
    with sqlite3.connect(DB_PATH) as conn:
        cur = conn.cursor()
        cur.execute(
            "INSERT INTO search_logs (user_id, tool, input, result, created_at) VALUES (?, ?, ?, ?, ?)",
            (
                session['user_id'],
                tool,
                input_text[:500] if input_text else '',
                result_summary[:500] if result_summary else '',
                datetime.utcnow().isoformat(),
            ),
        )
        conn.commit()


def is_account_active(user_data):
    """Check if user account is active and not expired"""
    if not user_data:
        return False
    
    # Check status
    if user_data.get('status') != 'active':
        return False
    
    # Check expiry
    expiry_date = user_data.get('expiry_date')
    if expiry_date:
        try:
            expiry = datetime.fromisoformat(expiry_date)
            if datetime.now() > expiry:
                # Auto-deactivate expired account
                with sqlite3.connect(DB_PATH) as conn:
                    cur = conn.cursor()
                    cur.execute("UPDATE users SET status = 'inactive' WHERE id = ?", (user_data['id'],))
                    conn.commit()
                return False
        except ValueError:
            pass
    
    return True

def has_tool_access(user_data, tool_name):
    """Check if user has access to specific tool"""
    if not user_data or not is_account_active(user_data):
        return False
    
    if user_data.get('is_admin'):
        return True
    
    allowed_tools = user_data.get('allowed_tools', 'all')
    if allowed_tools == 'all':
        return True
    
    if allowed_tools == 'none':
        return False
    
    try:
        allowed_list = json.loads(allowed_tools) if allowed_tools else []
        return tool_name in allowed_list
    except (json.JSONDecodeError, TypeError):
        return False

def get_user_usage_today(user_id):
    """Get user's usage count for today"""
    today = datetime.now().strftime('%Y-%m-%d')
    with sqlite3.connect(DB_PATH) as conn:
        cur = conn.cursor()
        cur.execute(
            "SELECT daily_count, weekly_count, monthly_count FROM user_usage WHERE user_id = ? AND date = ?",
            (user_id, today)
        )
        result = cur.fetchone()
        if result:
            return {'daily': result[0], 'weekly': result[1], 'monthly': result[2]}
        return {'daily': 0, 'weekly': 0, 'monthly': 0}

def increment_usage_count(user_id):
    """Increment user's usage count for today"""
    today = datetime.now().strftime('%Y-%m-%d')
    week_start = (datetime.now() - timedelta(days=datetime.now().weekday())).strftime('%Y-%m-%d')
    month_start = datetime.now().replace(day=1).strftime('%Y-%m-%d')
    
    with sqlite3.connect(DB_PATH) as conn:
        cur = conn.cursor()
        
        # Get current counts
        cur.execute(
            "SELECT daily_count, weekly_count, monthly_count FROM user_usage WHERE user_id = ? AND date = ?",
            (user_id, today)
        )
        result = cur.fetchone()
        
        if result:
            # Update existing record
            cur.execute(
                "UPDATE user_usage SET daily_count = daily_count + 1 WHERE user_id = ? AND date = ?",
                (user_id, today)
            )
        else:
            # Create new record
            cur.execute(
                "INSERT INTO user_usage (user_id, date, daily_count) VALUES (?, ?, 1)",
                (user_id, today)
            )
        
        # Update weekly count (sum of last 7 days)
        cur.execute(
            """
            UPDATE user_usage SET weekly_count = (
                SELECT COALESCE(SUM(daily_count), 0)
                FROM user_usage u2
                WHERE u2.user_id = user_usage.user_id
                AND u2.date >= ?
                AND u2.date <= ?
            ) WHERE user_id = ? AND date = ?
            """,
            (week_start, today, user_id, today)
        )
        
        # Update monthly count (sum of current month)
        cur.execute(
            """
            UPDATE user_usage SET monthly_count = (
                SELECT COALESCE(SUM(daily_count), 0)
                FROM user_usage u2
                WHERE u2.user_id = user_usage.user_id
                AND u2.date >= ?
                AND u2.date <= ?
            ) WHERE user_id = ? AND date = ?
            """,
            (month_start, today, user_id, today)
        )
        
        conn.commit()

def check_usage_limits(user_data):
    """Check if user has exceeded usage limits"""
    if not user_data or user_data.get('is_admin'):
        return True
    
    usage = get_user_usage_today(user_data['id'])
    
    # Check daily limit
    daily_limit = user_data.get('daily_limit', 50)
    if usage['daily'] >= daily_limit:
        return False
    
    # Check weekly limit
    weekly_limit = user_data.get('weekly_limit', 300)
    if usage['weekly'] >= weekly_limit:
        return False
    
    # Check monthly limit
    monthly_limit = user_data.get('monthly_limit', 1000)
    if usage['monthly'] >= monthly_limit:
        return False
    
    return True

def tool_access_required(tool_name: str):
    """Decorator to check tool access and usage limits"""
    def decorator(view_func):
        @wraps(view_func)
        def wrapper(*args, **kwargs):
            user_data = get_current_user()
            
            # Check if user is logged in
            if not user_data:
                return redirect(url_for('login', next=request.path))
            
            # Check if account is active
            if not is_account_active(user_data):
                session.clear()
                return render_page(
                    "Account Suspended",
                    f"""
                    <div class="container" style="max-width: 600px; margin: 2rem auto; text-align: center;">
                        <div class="error-container" style="background: var(--error-bg); color: var(--error-text); padding: 2rem; border-radius: 15px; border: 2px solid var(--error-border);">
                            <h2>🚫 Account Suspended</h2>
                            <p>Your account has been deactivated or has expired. Please contact the administrator for assistance.</p>
                            <a href="{url_for('home')}" class="btn" style="margin-top: 1rem;">Go to Home</a>
                        </div>
                    </div>
                    """
                )
            
            # Check tool access
            if not has_tool_access(user_data, tool_name):
                return render_page(
                    "Access Denied",
                    f"""
                    <div class="container" style="max-width: 600px; margin: 2rem auto; text-align: center;">
                        <div class="error-container" style="background: var(--error-bg); color: var(--error-text); padding: 2rem; border-radius: 15px; border: 2px solid var(--error-border);">
                            <h2>⛔ Access Denied</h2>
                            <p>You don't have permission to access the <strong>{tool_name}</strong> tool. Please contact your administrator.</p>
                            <a href="{url_for('home')}" class="btn" style="margin-top: 1rem;">Go to Home</a>
                        </div>
                    </div>
                    """
                )
            
            # Check usage limits (only for POST requests - actual tool usage)
            if request.method == 'POST' and not check_usage_limits(user_data):
                usage = get_user_usage_today(user_data['id'])
                return render_page(
                    "Usage Limit Exceeded",
                    f"""
                    <div class="container" style="max-width: 600px; margin: 2rem auto; text-align: center;">
                        <div class="error-container" style="background: var(--error-bg); color: var(--error-text); padding: 2rem; border-radius: 15px; border: 2px solid var(--error-border);">
                            <h2>📊 Usage Limit Exceeded</h2>
                            <p>You have reached your usage limit for the <strong>{tool_name}</strong> tool.</p>
                            <div style="margin: 1rem 0; text-align: left;">
                                <p><strong>Current Usage:</strong></p>
                                <ul style="list-style: none; padding: 0;">
                                    <li>Daily: {usage['daily']}/{user_data.get('daily_limit', 50)}</li>
                                    <li>Weekly: {usage['weekly']}/{user_data.get('weekly_limit', 300)}</li>
                                    <li>Monthly: {usage['monthly']}/{user_data.get('monthly_limit', 1000)}</li>
                                </ul>
                            </div>
                            <p>Please try again tomorrow or contact your administrator to increase your limits.</p>
                            <a href="{url_for('home')}" class="btn" style="margin-top: 1rem;">Go to Home</a>
                        </div>
                    </div>
                    """
                )
            
            # Increment usage count for POST requests
            if request.method == 'POST':
                increment_usage_count(user_data['id'])
            
            return view_func(*args, **kwargs)
        return wrapper
    return decorator

def log_tool_usage(tool_name: str):
    def decorator(view_func):
        @wraps(view_func)
        def wrapper(*args, **kwargs):
            response = view_func(*args, **kwargs)
            try:
                if request.method == 'POST' and session.get('user_id'):
                    input_text = ''
                    try:
                        input_text = json.dumps({k: v for k, v in request.form.items()})
                    except Exception:
                        input_text = ''
                    log_search(tool_name, input_text=input_text)
            except Exception:
                pass
            return response
        return wrapper
    return decorator

# Initialize NLTK data
try:
    nltk.data.find('tokenizers/punkt')
    nltk.data.find('corpora/stopwords')
except LookupError:
    nltk.download('punkt')
    nltk.download('stopwords')

# Initialize database on startup
init_db()

# Helper Functions
def get_birthstone(month):
    birthstones = {
        1: "Garnet", 2: "Amethyst", 3: "Aquamarine or Bloodstone",
        4: "Diamond", 5: "Emerald", 6: "Pearl, Moonstone, or Alexandrite",
        7: "Ruby", 8: "Peridot or Sardonyx", 9: "Sapphire",
        10: "Opal or Tourmaline", 11: "Topaz or Citrine", 
        12: "Turquoise, Zircon, or Tanzanite"
    }
    return birthstones.get(month, "Unknown")

def calculate_emi(principal, rate, tenure_months):
    monthly_rate = rate / 12 / 100
    emi = (principal * monthly_rate * (1 + monthly_rate)**tenure_months) / ((1 + monthly_rate)**tenure_months - 1)
    return emi

def render_page(title, form_html, result_html='', description=''):
    return f"""
    <!DOCTYPE html>
    <html lang="en">
    <head>
        <meta charset="UTF-8">
        <meta name="viewport" content="width=device-width, initial-scale=1.0">
        <title>{title} | Seo Sutra</title>
        <link rel="stylesheet" href="https://cdnjs.cloudflare.com/ajax/libs/font-awesome/6.4.0/css/all.min.css">
        <link href="https://fonts.googleapis.com/css2?family=Poppins:wght@300;400;500;600;700&display=swap" rel="stylesheet">
        <style>
            :root {{
                --primary: #4361ee;
                --secondary: #3f37c9;
                --accent: #4895ef;
                --dark: #1a1a2e;
                --light: #f8f9fa;
                --success: #4cc9f0;
                --warning: #f8961e;
                --danger: #f72585;
                --card-bg: #ffffff;
                --text: #333333;
                --text-light: #6c757d;
                --shadow: 0 4px 6px rgba(0, 0, 0, 0.1);
            }}

            [data-theme="dark"] {{
                --primary: #4895ef;
                --secondary: #4361ee;
                --accent: #3f37c9;
                --dark: #f8f9fa;
                --light: #1a1a2e;
                --card-bg: #16213e;
                --text: #f8f9fa;
                --text-light: #adb5bd;
                --shadow: 0 4px 6px rgba(0, 0, 0, 0.3);
            }}

            * {{
                margin: 0;
                padding: 0;
                box-sizing: border-box;
                transition: background-color 0.3s, color 0.3s;
            }}

            body {{
                font-family: 'Poppins', sans-serif;
                background-color: var(--light);
                color: var(--text);
                min-height: 100vh;
                padding: 20px;
            }}

            .container {{
                max-width: 1200px;
                margin: 0 auto;
                padding: 20px;
            }}

            header {{
                display: flex;
                justify-content: space-between;
                align-items: center;
                margin-bottom: 30px;
                flex-wrap: wrap;
            }}

            .logo {{
                display: flex;
                align-items: center;
                gap: 10px;
                font-size: 1.8rem;
                font-weight: 700;
                color: var(--primary);
            }}

            .logo i {{
                font-size: 2rem;
            }}

            .theme-toggle {{
                background: none;
                border: none;
                color: var(--text);
                font-size: 1.5rem;
                cursor: pointer;
            }}

            nav {{
                width: 100%;
                margin: 20px 0;
                background-color: var(--card-bg);
                border-radius: 10px;
                box-shadow: var(--shadow);
                padding: 15px;
            }}

            .nav-links {{
                display: flex;
                gap: 10px;
                overflow-x: auto;
                padding-bottom: 5px;
            }}

            .nav-links::-webkit-scrollbar {{
                height: 5px;
            }}

            .nav-links::-webkit-scrollbar-thumb {{
                background-color: var(--primary);
                border-radius: 5px;
            }}

            .nav-link {{
                padding: 8px 15px;
                background-color: var(--primary);
                color: white;
                border-radius: 5px;
                text-decoration: none;
                font-weight: 500;
                white-space: nowrap;
                transition: transform 0.2s, background-color 0.2s;
            }}

            .nav-link:hover {{
                background-color: var(--secondary);
                transform: translateY(-2px);
            }}

            .nav-link.active {{
                background-color: var(--accent);
            }}

            h1 {{
                font-size: 2.5rem;
                margin-bottom: 10px;
                color: var(--primary);
                text-align: center;
            }}

            h2 {{
                font-size: 1.8rem;
                margin-bottom: 15px;
                color: var(--text);
            }}

            .tool-description {{
                color: var(--text-light);
                margin-bottom: 20px;
                text-align: center;
                max-width: 800px;
                margin-left: auto;
                margin-right: auto;
            }}

            .card {{
                background-color: var(--card-bg);
                border-radius: 10px;
                box-shadow: var(--shadow);
                padding: 25px;
                margin-bottom: 30px;
                animation: fadeInUp 0.5s ease-out;
            }}

            @keyframes fadeInUp {{
                from {{ opacity: 0; transform: translateY(16px); }}
                to {{ opacity: 1; transform: translateY(0); }}
            }}

            form {{
                display: flex;
                flex-direction: column;
                gap: 15px;
            }}

            .form-group {{
                display: flex;
                flex-direction: column;
                gap: 5px;
            }}

            label {{
                font-weight: 500;
                color: var(--text);
            }}

            input, textarea, select {{
                padding: 12px 15px;
                border: 1px solid #ddd;
                border-radius: 5px;
                font-family: inherit;
                font-size: 1rem;
                background-color: var(--card-bg);
                color: var(--text);
                border-color: var(--text-light);
            }}

            textarea {{
                min-height: 120px;
                resize: vertical;
            }}

            button {{
                background-color: var(--primary);
                color: white;
                border: none;
                padding: 12px 20px;
                border-radius: 5px;
                font-size: 1rem;
                font-weight: 500;
                cursor: pointer;
                transition: background-color 0.2s, transform 0.2s;
            }}

            button:hover {{
                background-color: var(--secondary);
                transform: translateY(-2px);
            }}

            .result {{
                margin-top: 20px;
                padding: 20px;
                border-radius: 5px;
                background-color: rgba(67, 97, 238, 0.1);
                border-left: 4px solid var(--primary);
                animation: slideIn 0.3s ease-out;
            }}

            @keyframes slideIn {{
                from {{ opacity: 0; transform: translateX(-10px); }}
                to {{ opacity: 1; transform: translateX(0); }}
            }}

            .loading {{
                display: inline-block;
                width: 20px;
                height: 20px;
                border: 3px solid rgba(255,255,255,.3);
                border-radius: 50%;
                border-top-color: white;
                animation: spin 1s ease-in-out infinite;
                margin-right: 10px;
            }}

            @keyframes spin {{
                to {{ transform: rotate(360deg); }}
            }}

            .error {{
                color: var(--danger);
                background-color: rgba(247, 37, 133, 0.1);
                padding: 10px;
                border-radius: 5px;
                border-left: 4px solid var(--danger);
            }}

            .success {{
                color: var(--success);
                background-color: rgba(76, 201, 240, 0.1);
                padding: 10px;
                border-radius: 5px;
                border-left: 4px solid var(--success);
            }}

            .info-table {{
                width: 100%;
                border-collapse: collapse;
                margin-top: 15px;
            }}

            .info-table th, .info-table td {{
                padding: 12px;
                text-align: left;
                border-bottom: 1px solid var(--text-light);
            }}

            .info-table th {{
                background-color: rgba(67, 97, 238, 0.1);
                color: var(--primary);
            }}

            .keyword-list {{
                display: flex;
                flex-wrap: wrap;
                gap: 10px;
                margin-top: 15px;
            }}

            .keyword-item {{
                background-color: var(--primary);
                color: white;
                padding: 5px 10px;
                border-radius: 20px;
                font-size: 0.9rem;
            }}

            .social-preview {{
                max-width: 500px;
                border: 1px solid #ddd;
                border-radius: 10px;
                overflow: hidden;
                margin-top: 20px;
                background: white;
            }}

            .social-preview-image {{
                height: 260px;
                background: #f0f0f0;
                display: flex;
                align-items: center;
                justify-content: center;
                color: #999;
            }}

            .social-preview-content {{
                padding: 15px;
            }}

            .social-preview-domain {{
                color: #606770;
                font-size: 0.9rem;
                margin-bottom: 5px;
            }}

            .social-preview-title {{
                font-weight: bold;
                margin-bottom: 5px;
                color: #1d2129;
            }}

            .social-preview-description {{
                color: #606770;
                font-size: 0.9rem;
                line-height: 1.4;
            }}

            .tool-grid {{
                display: grid;
                grid-template-columns: repeat(auto-fill, minmax(280px, 1fr));
                gap: 20px;
                margin-top: 30px;
            }}

            .tool-card {{
                background-color: var(--card-bg);
                border-radius: 10px;
                box-shadow: var(--shadow);
                padding: 20px;
                transition: transform 0.3s, box-shadow 0.3s;
                cursor: pointer;
                text-decoration: none;
                color: inherit;
                display: block;
                position: relative;
                overflow: hidden;
            }}

            .tool-card:hover {{
                transform: translateY(-5px) scale(1.01);
                box-shadow: 0 14px 24px rgba(0, 0, 0, 0.12);
            }}

            .tool-card::after {{
                content: '';
                position: absolute;
                inset: 0;
                background: radial-gradient(600px circle at var(--x) var(--y), rgba(72,149,239,0.15), transparent 40%);
                opacity: 0;
                transition: opacity .3s;
            }}
            .tool-card:hover::after {{ opacity: 1; }}

            .tool-card i {{
                font-size: 2rem;
                color: var(--primary);
                margin-bottom: 15px;
            }}

            .tool-card h3 {{
                margin-bottom: 10px;
                color: var(--primary);
            }}

            .tool-card p {{
                color: var(--text-light);
                font-size: 0.9rem;
            }}

            @media (max-width: 768px) {{
                .container {{
                    padding: 10px;
                }}

                .nav-links {{
                    flex-wrap: wrap;
                }}

                .card {{
                    padding: 15px;
                }}

                h1 {{
                    font-size: 2rem;
                }}

                h2 {{
                    font-size: 1.5rem;
                }}
            }}
        </style>
    </head>
    <body>
        <div class="container">
            <header>
                <div class="logo">
                    <i class="fas fa-chart-line"></i>
                    <span>SEO SUTRA</span>
                </div>
                <div style="display:flex; align-items:center; gap:10px;">
                    {f'<span style="color: var(--text-light); font-size: 0.95rem;">Hi, {session.get("user_name", "User")}</span>' if session.get('user_id') else ''}
                    {f'<a href="/profile" class="nav-link" style="padding:6px 10px;">Profile</a>' if session.get('user_id') else ''}
                    {f'<a href="/admin" class="nav-link" style="padding:6px 10px;">Admin</a>' if session.get('is_admin') else ''}
                    {f'<a href="/logout" class="nav-link" style="padding:6px 10px;">Logout</a>' if session.get('user_id') else '<a href="/login" class="nav-link" style="padding:6px 10px;">Login</a><a href="/register" class="nav-link" style="padding:6px 10px;">Register</a>'}
                    <button class="theme-toggle" id="themeToggle">
                        <i class="fas fa-moon"></i>
                    </button>
                </div>
            </header>

            <nav style="position: sticky; top: 10px; z-index: 10;">
                <div class="nav-links">
                    <a href="/" class="nav-link {'active' if title == 'Welcome' else ''}"><i class="fas fa-home"></i> Home</a>
                    <a href="/domain" class="nav-link {'active' if title == 'Domain Age Checker' else ''}"><i class="fas fa-calendar-alt"></i> Domain Age</a>
                    <a href="/meta" class="nav-link {'active' if title == 'Meta Tag Analyzer' else ''}"><i class="fas fa-tags"></i> Meta Tags</a>
                    <a href="/ssl" class="nav-link {'active' if title == 'SSL Certificate Checker' else ''}"><i class="fas fa-lock"></i> SSL Check</a>
                    <a href="/status" class="nav-link {'active' if title == 'HTTP Status Code Checker' else ''}"><i class="fas fa-code"></i> Status Code</a>
                    <a href="/backlinks" class="nav-link {'active' if title == 'Backlink Checker' else ''}"><i class="fas fa-link"></i> Backlinks</a>
                    <a href="/speed" class="nav-link {'active' if title == 'Page Speed Insights' else ''}"><i class="fas fa-tachometer-alt"></i> Page Speed</a>
                    <a href="/social" class="nav-link {'active' if title == 'Social Media Preview' else ''}"><i class="fas fa-share-alt"></i> Social Preview</a>
                    <a href="/keywords" class="nav-link {'active' if title == 'Keyword Density Checker' else ''}"><i class="fas fa-key"></i> Keywords</a>
                    <a href="/grammar" class="nav-link {'active' if title == 'Grammar Checker' else ''}"><i class="fas fa-spell-check"></i> Grammar</a>
                    <a href="/schema" class="nav-link {'active' if title == 'Schema Markup' else ''}"><i class="fas fa-code"></i> Schema</a>
                    <a href="/robots" class="nav-link {'active' if title == 'robots.txt Analyzer' else ''}"><i class="fas fa-robot"></i> Robots</a>
                    <a href="/sitemap" class="nav-link {'active' if title == 'Sitemap Analyzer' else ''}"><i class="fas fa-sitemap"></i> Sitemap</a>
                    <a href="/broken-links" class="nav-link {'active' if title == 'Broken Links' else ''}"><i class="fas fa-unlink"></i> Broken Links</a>
                    <a href="/keyword-gap" class="nav-link {'active' if title == 'Keyword Gap' else ''}"><i class="fas fa-project-diagram"></i> Keyword Gap</a>
                    <a href="/qr" class="nav-link {'active' if title == 'QR Tools' else ''}"><i class="fas fa-qrcode"></i> QR</a>
                    <a href="/rank-check" class="nav-link {'active' if title == 'Seobility Rank Checker' else ''}"><i class="fas fa-trophy"></i> Rank Check</a>
                    <a href="/seo-compare" class="nav-link {'active' if title == 'Seobility Compare' else ''}"><i class="fas fa-exchange-alt"></i> SEO Compare</a>
                    <a href="/services" class="nav-link {'active' if title == 'Our Services' else ''}"><i class="fas fa-briefcase"></i> Services</a>
                    <a href="/team" class="nav-link {'active' if title == 'Our Team' else ''}"><i class="fas fa-users"></i> Team</a>
                    <a href="/gallery" class="nav-link {'active' if title == 'Gallery' else ''}"><i class="fas fa-images"></i> Gallery</a>
                    <a href="/features" class="nav-link {'active' if title == 'Seobility Features' else ''}"><i class="fas fa-star"></i> Features</a>
                    <a href="/contact" class="nav-link {'active' if title == 'Contact Us' else ''}"><i class="fas fa-envelope"></i> Contact</a>
                </div>
            </nav>

            <main>
                <h1>{title}</h1>
                {f'<p class="tool-description">{description}</p>' if description else ''}
                
                <div class="card">
                    {form_html}
                    {result_html if result_html else ''}
                </div>
            </main>
        </div>

        <script>
            // Theme toggle functionality
            const themeToggle = document.getElementById('themeToggle');
            const icon = themeToggle.querySelector('i');
            
            // Check for saved theme preference or use preferred color scheme
            const savedTheme = localStorage.getItem('theme') || 
                              (window.matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light');
            
            // Apply the saved theme
            document.documentElement.setAttribute('data-theme', savedTheme);
            icon.className = savedTheme === 'dark' ? 'fas fa-sun' : 'fas fa-moon';
            
            // Toggle theme on button click
            themeToggle.addEventListener('click', () => {{
                const currentTheme = document.documentElement.getAttribute('data-theme');
                const newTheme = currentTheme === 'dark' ? 'light' : 'dark';
                
                document.documentElement.setAttribute('data-theme', newTheme);
                icon.className = newTheme === 'dark' ? 'fas fa-sun' : 'fas fa-moon';
                localStorage.setItem('theme', newTheme);
            }});
            
            // Card spotlight hover
            document.querySelectorAll('.tool-card').forEach(function(card) {{
                card.addEventListener('mousemove', function(e) {{
                    const rect = card.getBoundingClientRect();
                    card.style.setProperty('--x', (e.clientX - rect.left) + 'px');
                    card.style.setProperty('--y', (e.clientY - rect.top) + 'px');
                }});
            }});

            // Add loading animation to form buttons
            document.addEventListener('submit', function(e) {{
                const form = e.target;
                const button = form.querySelector('button[type="submit"]');
                if (button) {{
                    button.innerHTML = '<span class="loading"></span> Processing...';
                    button.disabled = true;
                }}
            }});
        </script>
        <footer style="margin-top:40px; padding:20px; background: var(--card-bg); border-top:1px solid var(--text-light);">
            <div style="display:grid; grid-template-columns: repeat(auto-fit, minmax(200px,1fr)); gap: 12px;">
                <div>
                    <h4 style="color:var(--primary)">SEO SUTRA</h4>
                    <p class="tool-description" style="text-align:left">Tools for smarter SEO decisions.</p>
                </div>
                <div>
                    <h4 style="color:var(--primary)">Quick Links</h4>
                    <ul style="list-style:none; margin-top:8px;">
                        <li><a href="/services">Services</a></li>
                        <li><a href="/team">Team</a></li>
                        <li><a href="/contact">Contact</a></li>
                    </ul>
                </div>
                <div>
                    <h4 style="color:var(--primary)">Follow</h4>
                    <p><i class="fab fa-facebook"></i> <i class="fab fa-twitter"></i> <i class="fab fa-linkedin"></i> <i class="fab fa-instagram"></i></p>
                </div>
            </div>
            <div style="margin-top:10px; color:var(--text-light); font-size:0.9rem">© {datetime.now().year} SEO SUTRA. All rights reserved.</div>
        </footer>
    </body>
    </html>
    """

@app.route('/')
def home():
    # Define all tools with their access keys
    all_tools = [
        {
            'icon': 'fas fa-calendar-alt',
            'title': 'Domain Age',
            'description': 'Check when a domain was registered and its current age',
            'link': '/domain',
            'tool_key': 'domain_age'
        },
        {
            'icon': 'fas fa-tags',
            'title': 'Meta Tags',
            'description': 'Analyze meta tags including title, description and keywords',
            'link': '/meta',
            'tool_key': 'meta_tags'
        },
        {
            'icon': 'fas fa-lock',
            'title': 'SSL Check',
            'description': 'Verify SSL certificate validity and expiration date',
            'link': '/ssl',
            'tool_key': 'ssl_check'
        },
        {
            'icon': 'fas fa-code',
            'title': 'Status Code',
            'description': 'Check HTTP status code of any URL',
            'link': '/status',
            'tool_key': 'status_code'
        },
        {
            'icon': 'fas fa-link',
            'title': 'Backlink Checker',
            'description': 'Find backlinks for any domain (simulated)',
            'link': '/backlinks',
            'tool_key': 'backlinks'
        },
        {
            'icon': 'fas fa-tachometer-alt',
            'title': 'Page Speed',
            'description': 'Get performance insights for web pages',
            'link': '/speed',
            'tool_key': 'page_speed'
        },
        {
            'icon': 'fas fa-share-alt',
            'title': 'Social Preview',
            'description': 'See how your page will look when shared on social media',
            'link': '/social',
            'tool_key': 'social_preview'
        },
        {
            'icon': 'fas fa-key',
            'title': 'Keyword Density',
            'description': 'Analyze keyword frequency and density on a page',
            'link': '/keywords',
            'tool_key': 'keyword_density'
        },
        {
            'icon': 'fas fa-spell-check',
            'title': 'Grammar Check',
            'description': 'Check your text for grammar and spelling issues',
            'link': '/grammar',
            'tool_key': 'grammar_check'
        },
        {
            'icon': 'fas fa-birthday-cake',
            'title': 'Age Calculator',
            'description': 'Calculate age from birth date to current or specific date',
            'link': '/age',
            'tool_key': 'age_calculator'
        },
        {
            'icon': 'fas fa-calculator',
            'title': 'EMI Calculator',
            'description': 'Calculate Equated Monthly Installments for loans',
            'link': '/emi',
            'tool_key': 'emi_calculator'
        } ,
        {
            'icon': 'fas fa-search',
            'title': 'Search Console',
            'description': 'Simulated clicks, impressions and CTR overview',
            'link': '/search-console',
            'tool_key': 'search_console'
        },
        {
            'icon': 'fas fa-search',
            'title': 'Universal Scanner',
            'description': 'Scan for emails, websites, phone numbers, or text info',
            'link': '/scanner',
            'tool_key': 'universal_scanner'
        },
        {
            'icon': 'fas fa-code',
            'title': 'Schema Markup',
            'description': 'Extract and validate JSON-LD structured data',
            'link': '/schema',
            'tool_key': 'schema_extractor'
        },
        {
            'icon': 'fas fa-robot',
            'title': 'robots.txt Analyzer',
            'description': 'Check disallow/allow rules and sitemap entries',
            'link': '/robots',
            'tool_key': 'robots_analyzer'
        },
        {
            'icon': 'fas fa-sitemap',
            'title': 'Sitemap Analyzer',
            'description': 'Parse sitemap.xml and list discoverable URLs',
            'link': '/sitemap',
            'tool_key': 'sitemap_parser'
        },
        {
            'icon': 'fas fa-unlink',
            'title': 'Broken Links',
            'description': 'Find broken links on a page (limited scan)',
            'link': '/broken-links',
            'tool_key': 'broken_links'
        },
        {
            'icon': 'fas fa-project-diagram',
            'title': 'Keyword Gap',
            'description': 'Compare keywords between you and a competitor',
            'link': '/keyword-gap',
            'tool_key': 'keyword_gap'
        },
        {
            'icon': 'fas fa-key',
            'title': 'Keyword Analysis',
            'description': 'Simulated search volume, difficulty, CPC and SERP',
            'link': '/keyword-analysis',
            'tool_key': 'keyword_analysis'
        },
        {
            'icon': 'fas fa-trophy',
            'title': 'Website Ranking Checker',
            'description': 'Check your domain rank for a keyword (top 50, Bing SERP)',
            'link': '/rank-check',
            'tool_key': 'rank_checker'
        },
        {
            'icon': 'fas fa-exchange-alt',
            'title': 'SEO Compare',
            'description': 'Compare on-page SEO of two URLs',
            'link': '/seo-compare',
            'tool_key': 'seo_compare'
        },
        {
            'icon': 'fas fa-qrcode',
            'title': 'QR Tools',
            'description': 'Generate and scan QR codes',
            'link': '/qr',
            'tool_key': 'qr_tools'
        }
    ]
    
    # Always available pages (not tools that require access control)
    static_pages = [
        {
            'icon': 'fas fa-star',
            'title': 'Features',
            'description': 'Highlights of our SEO tool suite',
            'link': '/features'
        },
        {
            'icon': 'fas fa-briefcase',
            'title': 'Our Services',
            'description': 'What we offer',
            'link': '/services'
        },
        {
            'icon': 'fas fa-users',
            'title': 'Team',
            'description': 'Meet our team',
            'link': '/team'
        },
        {
            'icon': 'fas fa-images',
            'title': 'Gallery',
            'description': 'Work snaps and visuals',
            'link': '/gallery'
        },
        {
            'icon': 'fas fa-envelope',
            'title': 'Contact Us',
            'description': 'Reach out to us',
            'link': '/contact'
        }
    ]
    
    # Filter tools based on user permissions
    user_data = get_current_user()
    if user_data and is_account_active(user_data):
        # Filter tools based on access permissions
        tools = []
        for tool in all_tools:
            if has_tool_access(user_data, tool['tool_key']):
                tools.append(tool)
        # Add static pages
        tools.extend(static_pages)
    else:
        # Show all tools for non-logged users (they'll be redirected on access)
        tools = all_tools + static_pages
    
    tool_cards = ''.join([
        f'<a href="{tool["link"]}" class="tool-card">'
        f'<i class="{tool["icon"]}"></i>'
        f'<h3>{tool["title"]}</h3>'
        f'<p>{tool["description"]}</p>'
        '</a>'
        for tool in tools
    ])
    
    content = f"""
    <h2>SEO Tools for Digital Marketers</h2>
    <p class="tool-description">
        A comprehensive suite of SEO tools to help you analyze and optimize your website. 
        Select a tool below to get started.
    </p>
    <div class="tool-grid">
        {tool_cards}
    </div>
    """
    
    return render_page(
        "Welcome",
        content,
        description="Comprehensive SEO tools for website analysis and optimization"
    )

@app.route('/rank-check', methods=['GET', 'POST'])
@tool_access_required('rank_checker')
def rank_check():
    """Simple in-app ranking check using Bing HTML (top 50)."""
    result = ''
    if request.method == 'POST':
        keyword = request.form.get('keyword', '').strip()
        domain = request.form.get('domain', '').strip().lower()
        locale = request.form.get('locale', 'en-US')
        if keyword and domain:
            try:
                params = { 'q': keyword }
                headers = {
                    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36',
                    'Accept-Language': locale,
                }
                serp = []
                for page in range(0, 5):  # top 50 (10 per page)
                    url = f'https://www.bing.com/search?first={page*10+1}'
                    r = requests.get(url, params=params, headers=headers, timeout=10)
                    s = BeautifulSoup(r.text, 'html.parser')
                    for idx, h in enumerate(s.select('li.b_algo h2 a'), start=1 + page*10):
                        href = h.get('href', '')
                        serp.append({'pos': idx, 'title': h.get_text(strip=True), 'url': href})
                hits = [row for row in serp if domain in (urlparse(row['url']).netloc or '')]
                rows = ''.join(
                    f"<tr><td>{row['pos']}</td><td><a href='{row['url']}' target='_blank'>{row['title']}</a></td><td>{urlparse(row['url']).netloc}</td></tr>"
                    for row in hits
                ) or "<tr><td colspan='3'>No results found for your domain in top 50.</td></tr>"
                serp_rows = ''.join(
                    f"<tr><td>{row['pos']}</td><td><a href='{row['url']}' target='_blank'>{row['title']}</a></td><td>{urlparse(row['url']).netloc}</td></tr>"
                    for row in serp[:50]
                )
                result = f"""
                <div class='result'>
                    <h3>Ranking Results</h3>
                    <p><strong>Keyword:</strong> {keyword} &nbsp; <strong>Domain:</strong> {domain}</p>
                    <h4 style='color:var(--primary)'>Your Listings</h4>
                    <table class='info-table'><tr><th>Pos</th><th>Title</th><th>Domain</th></tr>{rows}</table>
                    <h4 style='color:var(--primary); margin-top:16px;'>Top 50 Overview (Bing)</h4>
                    <div style='max-height:300px;overflow:auto;'>
                        <table class='info-table'><tr><th>Pos</th><th>Title</th><th>Domain</th></tr>{serp_rows}</table>
                    </div>
                </div>
                """
            except Exception as e:
                result = f"<div class='error'>Error: {str(e)}</div>"
    form = """
    <form method='POST'>
        <div class='form-group'>
            <label for='keyword'>Keyword</label>
            <input id='keyword' name='keyword' placeholder='e.g. best seo tools' required>
        </div>
        <div class='form-group'>
            <label for='domain'>Your Domain</label>
            <input id='domain' name='domain' placeholder='example.com' required>
        </div>
        <div class='form-group'>
            <label for='locale'>Locale</label>
            <select id='locale' name='locale'>
                <option value='en-US'>English (US)</option>
                <option value='en-IN'>English (IN)</option>
                <option value='en-GB'>English (UK)</option>
            </select>
        </div>
        <button type='submit'>Check Ranking</button>
    </form>
    """
    return render_page('Website Ranking Checker', form, result, description='Check approximate ranking (Bing, top 50) without third-party APIs')


@app.route('/seo-compare', methods=['GET', 'POST'])
@tool_access_required('seo_compare')
def seo_compare():
    """Compare two URLs on basic on-page signals (title, description, h1-h3, word count)."""
    result = ''
    if request.method == 'POST':
        url1 = request.form.get('url1', '').strip()
        url2 = request.form.get('url2', '').strip()
        try:
            def analyze(url: str):
                if not url.startswith('http'):
                    url_full = 'https://' + url
                else:
                    url_full = url
                res = requests.get(url_full, timeout=12)
                s = BeautifulSoup(res.text, 'html.parser')
                title = (s.title.string.strip() if s.title else '')
                desc_tag = s.find('meta', attrs={'name': 'description'})
                desc = (desc_tag['content'].strip() if desc_tag and desc_tag.has_attr('content') else '')
                h1 = [h.get_text(strip=True) for h in s.find_all('h1')][:3]
                h2 = [h.get_text(strip=True) for h in s.find_all('h2')][:5]
                h3 = [h.get_text(strip=True) for h in s.find_all('h3')][:5]
                text = ' '.join(s.stripped_strings)
                words = word_tokenize(text.lower())
                sw = set(stopwords.words('english'))
                words = [w for w in words if w.isalpha() and w not in sw]
                freq = Counter(words)
                top = freq.most_common(10)
                return {
                    'url': url_full,
                    'title': title,
                    'desc': desc,
                    'h1': h1,
                    'h2': h2,
                    'h3': h3,
                    'word_count': len(words),
                    'top_terms': top,
                }
            a = analyze(url1)
            b = analyze(url2)
            def render_block(d):
                term_rows = ''.join(f"<tr><td>{w}</td><td>{c}</td></tr>" for w, c in d['top_terms'])
                return f"""
                <div class='card'>
                    <h4 style='color:var(--primary)'>{d['url']}</h4>
                    <table class='info-table'>
                        <tr><th>Title</th><td>{d['title'] or '—'}</td></tr>
                        <tr><th>Description</th><td>{d['desc'] or '—'}</td></tr>
                        <tr><th>H1</th><td>{'<br/>'.join(d['h1']) or '—'}</td></tr>
                        <tr><th>H2</th><td>{'<br/>'.join(d['h2']) or '—'}</td></tr>
                        <tr><th>H3</th><td>{'<br/>'.join(d['h3']) or '—'}</td></tr>
                        <tr><th>Word Count (no stopwords)</th><td>{d['word_count']}</td></tr>
                    </table>
                    <h5 style='margin-top:10px;color:var(--primary)'>Top Terms</h5>
                    <table class='info-table'><tr><th>Term</th><th>Count</th></tr>{term_rows}</table>
                </div>
                """
            result = f"""
            <div class='result'>
                <h3>SEO Compare</h3>
                <div class='tool-grid'>{render_block(a)}{render_block(b)}</div>
            </div>
            """
        except Exception as e:
            result = f"<div class='error'>Error: {str(e)}</div>"
    form = """
    <form method='POST'>
        <div class='form-group'>
            <label for='url1'>Your URL</label>
            <input type='url' id='url1' name='url1' placeholder='https://yoursite.com/page' required>
        </div>
        <div class='form-group'>
            <label for='url2'>Competitor URL</label>
            <input type='url' id='url2' name='url2' placeholder='https://competitor.com/page' required>
        </div>
        <button type='submit'>Compare</button>
    </form>
    """
    return render_page('SEO Compare', form, result, description='Basic on-page signal comparison for two URLs')


@app.route('/features')
def features_page():
    content = """
    <div class='card' style='animation: fadeIn 0.6s;'>
        <h3 style='color:var(--primary)'>Features</h3>
        <ul style='margin-left:20px; margin-top:10px;'>
            <li>Meta and Social Tag Analyzer</li>
            <li>Website Ranking Checker (Bing, in-app)</li>
            <li>SEO Compare (two URLs, on-page signals)</li>
            <li>Keyword Analysis and Gap Finder</li>
            <li>Page Speed and Broken Links</li>
        </ul>
    </div>
    """
    return render_page('Features', content)


@app.route('/services')
def services_page():
    cards = ''
    services = [
        ('Technical SEO Audit', 'fas fa-tools', 'Site health, indexing, CWV, and crawlability.'),
        ('Keyword Strategy', 'fas fa-lightbulb', 'Mapping keywords to pages and clusters.'),
        ('Content Optimization', 'fas fa-pen', 'On-page improvements and content briefs.'),
        ('Link Building', 'fas fa-link', 'White-hat outreach and digital PR.'),
        ('Analytics & Reporting', 'fas fa-chart-line', 'Dashboards and actionable insights.'),
    ]
    for title, icon, desc in services:
        cards += f"<div class='tool-card' style='animation: fadeIn 0.4s;'><i class='{icon}'></i><h3>{title}</h3><p>{desc}</p></div>"
    content = f"""
    <h2>Our Services</h2>
    <div class='tool-grid'>{cards}</div>
    """
    return render_page('Our Services', content)


@app.route('/team')
def team_page():
    members = [
        ('Prashant Jadhav', 'Founder & SEO Lead'),
        ('A. Sharma', 'Technical SEO Specialist'),
        ('M. Khan', 'Content Strategist'),
        ('R. Singh', 'Link Building Manager'),
    ]
    items = ''.join(
        f"<div class='tool-card' style='text-align:center; animation: fadeIn 0.4s;'>"
        f"<div style='width:96px;height:96px;border-radius:50%;background:#eee;margin:0 auto 10px;display:flex;align-items:center;justify-content:center;'><i class='fas fa-user' style='font-size:2rem;color:#999;'></i></div>"
        f"<h3>{name}</h3><p class='tool-description' style='text-align:center'>{role}</p></div>"
        for name, role in members
    )
    content = f"""
    <h2>Our Team</h2>
    <div class='tool-grid'>{items}</div>
    """
    return render_page('Our Team', content)


@app.route('/gallery')
def gallery_page():
    # Placeholder gallery tiles (replace with real images/URLs)
    tiles = ''.join(
        f"<div class='tool-card' style='padding:0;overflow:hidden;animation: fadeIn 0.4s;'><div style='height:160px;background:linear-gradient(135deg,#4361ee22,#f7258522);display:flex;align-items:center;justify-content:center;color:#777'>Image {i+1}</div></div>"
        for i in range(9)
    )
    content = f"""
    <h2>Gallery</h2>
    <div class='tool-grid'>{tiles}</div>
    """
    return render_page('Gallery', content)


@app.route('/qr', methods=['GET', 'POST'])
@tool_access_required('qr_tools')
def qr_tools():
    result = ''
    if request.method == 'POST':
        action = request.form.get('action', 'generate')
        if action == 'generate':
            if not qrcode or not Image:
                result = "<div class='error'>QR generation requires 'qrcode' and 'Pillow' libraries. Install: pip install qrcode[pil]</div>"
            else:
                data = request.form.get('data', '')
                level = request.form.get('level', 'M')
                error_map = {'L': ERROR_CORRECT_L, 'M': ERROR_CORRECT_M, 'Q': ERROR_CORRECT_Q, 'H': ERROR_CORRECT_H}
                ec = error_map.get(level, ERROR_CORRECT_M)
                logo_file = request.files.get('logo')
                qr = qrcode.QRCode(error_correction=ec, box_size=10, border=2)
                qr.add_data(data)
                qr.make(fit=True)
                img = qr.make_image(fill_color="black", back_color="white").convert('RGB')
                if logo_file and logo_file.filename:
                    try:
                        logo_img = Image.open(logo_file.stream).convert('RGBA')
                        max_w = img.size[0] // 4
                        ratio = min(max_w / logo_img.size[0], max_w / logo_img.size[1])
                        new_size = (int(logo_img.size[0]*ratio), int(logo_img.size[1]*ratio))
                        logo_img = logo_img.resize(new_size)
                        pos = ((img.size[0] - new_size[0]) // 2, (img.size[1] - new_size[1]) // 2)
                        img.paste(logo_img, pos, logo_img)
                    except Exception:
                        pass
                buf = io.BytesIO()
                img.save(buf, format='PNG')
                b64 = base64.b64encode(buf.getvalue()).decode('ascii')
                result = f"""
                <div class='result' style='text-align:center'>
                    <h3>Your QR Code</h3>
                    <img alt='QR' src='data:image/png;base64,{b64}' style='max-width:280px;width:100%;height:auto;border-radius:8px;border:1px solid #ddd' />
                    <p style='margin-top:8px'><a download='qr.png' href='data:image/png;base64,{b64}' class='nav-link'>Download QR</a></p>
                </div>
                """
        elif action == 'scan':
            if not qr_decode or not Image:
                result = "<div class='error'>QR scan requires 'pyzbar' and 'Pillow'. Install: pip install pyzbar pillow</div>"
            else:
                img_file = request.files.get('qrfile')
                if not img_file or not img_file.filename:
                    result = "<div class='error'>Please upload an image containing a QR code.</div>"
                else:
                    try:
                        img = Image.open(img_file.stream)
                        codes = qr_decode(img)
                        if codes:
                            items = ''.join(f"<li>{c.data.decode('utf-8','ignore')}</li>" for c in codes)
                            result = f"<div class='result'><h3>Decoded Content</h3><ul style='margin-left:20px'>{items}</ul></div>"
                        else:
                            result = "<div class='result'><h3>No QR code detected in the image.</h3></div>"
                    except Exception as e:
                        result = f"<div class='error'>Error: {str(e)}</div>"
    form = """
    <div class='card'>
        <h3 style='color:var(--primary)'>1. Create a QR Code</h3>
        <form method='POST' enctype='multipart/form-data'>
            <input type='hidden' name='action' value='generate'>
            <div class='form-group'>
                <label for='data'>Enter your Website or Text</label>
                <input type='text' id='data' name='data' placeholder='https://www.myweb.com/' required>
            </div>
            <div class='form-group'>
                <label for='level'>Error Correction Level</label>
                <select id='level' name='level'>
                    <option value='L'>L (Low)</option>
                    <option value='M' selected>M (Medium)</option>
                    <option value='Q'>Q (Quartile)</option>
                    <option value='H'>H (High)</option>
                </select>
            </div>
            <div class='form-group'>
                <label>Logo (optional)</label>
                <input type='file' name='logo' accept='.jpg,.jpeg,.png'>
            </div>
            <button type='submit'>Generate QR</button>
        </form>
    </div>
    <div class='card'>
        <h3 style='color:var(--primary)'>2. Scan a QR Code</h3>
        <form method='POST' enctype='multipart/form-data'>
            <input type='hidden' name='action' value='scan'>
            <div class='form-group'>
                <label>Upload Image</label>
                <input type='file' name='qrfile' accept='image/*' required>
            </div>
            <button type='submit'>Scan</button>
        </form>
    </div>
    """
    return render_page('QR Tools', form, result, description='Generate and scan QR codes')

@app.route('/contact', methods=['GET', 'POST'])
def contact_page():
    result = ''
    if request.method == 'POST':
        name = request.form.get('name', '')
        email = request.form.get('email', '')
        subject = request.form.get('subject', '')
        message = request.form.get('message', '')
        if not name or not email or not message:
            result = "<div class='error'>Please fill name, email, and message.</div>"
        else:
            with sqlite3.connect(DB_PATH) as conn:
                cur = conn.cursor()
                cur.execute(
                    'INSERT INTO contact_messages (name, email, subject, message, created_at) VALUES (?, ?, ?, ?, ?)',
                    (name, email, subject, message, datetime.utcnow().isoformat())
                )
                conn.commit()
            result = "<div class='success'>Thanks! We have received your message.</div>"
    form = """
    <form method='POST'>
        <div class='form-group'>
            <label for='name'>Name</label>
            <input id='name' name='name' required>
        </div>
        <div class='form-group'>
            <label for='email'>Email</label>
            <input type='email' id='email' name='email' required>
        </div>
        <div class='form-group'>
            <label for='subject'>Subject</label>
            <input id='subject' name='subject'>
        </div>
        <div class='form-group'>
            <label for='message'>Message</label>
            <textarea id='message' name='message' required></textarea>
        </div>
        <button type='submit'>Send</button>
    </form>
    <div class='card' style='margin-top:20px'>
        <h4 style='color:var(--primary)'>Other ways to reach us</h4>
        <p>Email: support@seosutra.example</p>
        <p>Phone: +91 00000 00000</p>
    </div>
    """
    return render_page('Contact Us', form, result, description='Send us a message and we will get back to you')


# Authentication routes
@app.route('/register', methods=['GET', 'POST'], endpoint='register_user')
def register():
    result = ''
    if request.method == 'POST':
        name = request.form.get('name', '').strip()
        email = request.form.get('email', '').strip().lower()
        password = request.form.get('password', '')
        if not name or not email or not password:
            result = '<div class="error">All fields are required.</div>'
        else:
            try:
                password_hash = generate_password_hash(password)
                with sqlite3.connect(DB_PATH) as conn:
                    cur = conn.cursor()
                    cur.execute(
                        'INSERT INTO users (name, email, password_hash, created_at) VALUES (?, ?, ?, ?)',
                        (name, email, password_hash, datetime.utcnow().isoformat())
                    )
                    conn.commit()
                result = '<div class="success">Registration successful. You can now login.</div>'
            except sqlite3.IntegrityError:
                result = '<div class="error">Email already registered.</div>'

    form = """
    <form method="POST">
        <div class="form-group">
            <label for="name">Full Name</label>
            <input type="text" id="name" name="name" placeholder="Your name" required>
        </div>
        <div class="form-group">
            <label for="email">Email</label>
            <input type="email" id="email" name="email" placeholder="you@example.com" required>
        </div>
        <div class="form-group">
            <label for="password">Password</label>
            <input type="password" id="password" name="password" required>
        </div>
        <button type="submit">Create Account</button>
    </form>
    <p style="margin-top:10px;">Already have an account? <a href="/login">Login</a></p>
    """
    return render_page('Register', form, result, description='Create your account to save history and access more tools')


@app.route('/login', methods=['GET', 'POST'], endpoint='login_user')
def login():
    ...

    result = ''
    next_url = request.args.get('next', '/')
    if request.method == 'POST':
        email = request.form.get('email', '').strip().lower()
        password = request.form.get('password', '')
        with sqlite3.connect(DB_PATH) as conn:
            conn.row_factory = sqlite3.Row
            cur = conn.cursor()
            cur.execute('SELECT * FROM users WHERE email=?', (email,))
            user = cur.fetchone()
            if user and check_password_hash(user['password_hash'], password):
                session['user_id'] = user['id']
                session['user_name'] = user['name']
                session['is_admin'] = bool(user['is_admin'])
                return redirect(next_url or url_for('home'))
            else:
                result = '<div class="error">Invalid email or password.</div>'

    form = f"""
    <form method=\"POST\">
        <div class=\"form-group\">
            <label for=\"email\">Email</label>
            <input type=\"email\" id=\"email\" name=\"email\" placeholder=\"you@example.com\" required>
        </div>
        <div class=\"form-group\">
            <label for=\"password\">Password</label>
            <input type=\"password\" id=\"password\" name=\"password\" required>
        </div>
        <input type=\"hidden\" name=\"next\" value=\"{next_url}\">
        <button type=\"submit\">Login</button>
    </form>
    <p style=\"margin-top:10px;\">No account? <a href=\"/register\">Register</a></p>
    """
    return render_page('Login', form, result, description='Login to access your profile and saved history')


@app.route('/logout')
def logout():
    session.clear()
    return redirect(url_for('home'))


@app.route('/profile')
@login_required
def profile():
    user = get_current_user()
    with sqlite3.connect(DB_PATH) as conn:
        conn.row_factory = sqlite3.Row
        cur = conn.cursor()
        cur.execute(
            'SELECT tool, input, result, created_at FROM search_logs WHERE user_id = ? ORDER BY id DESC LIMIT 50',
            (user['id'],)
        )
        logs = cur.fetchall()

    rows = ''.join(
        f"<tr><td>{l['created_at']}</td><td>{l['tool']}</td><td>{(l['input'] or '')[:60]}</td><td>{(l['result'] or '')[:60]}</td></tr>"
        for l in logs
    )

    content = f"""
    <h2>Profile</h2>
    <table class=\"info-table\">
        <tr><th>Name</th><td>{user['name']}</td></tr>
        <tr><th>Email</th><td>{user['email']}</td></tr>
        <tr><th>Member Since</th><td>{user['created_at'].split('T')[0]}</td></tr>
        <tr><th>Role</th><td>{'Admin' if user['is_admin'] else 'User'}</td></tr>
    </table>

    <h4 style=\"margin-top: 20px; color: var(--primary);\">Recent Searches</h4>
    <table class=\"info-table\">
        <tr><th>Time</th><th>Tool</th><th>Input</th><th>Result</th></tr>
        {rows if rows else '<tr><td colspan=\"4\">No history yet.</td></tr>'}
    </table>
    """

    return render_page('Your Profile', content)


@app.route('/admin')
@admin_required
def admin():
    with sqlite3.connect(DB_PATH) as conn:
        conn.row_factory = sqlite3.Row
        cur = conn.cursor()
        cur.execute('SELECT id, name, email, is_admin, created_at FROM users ORDER BY id DESC LIMIT 100')
        users = cur.fetchall()
        cur.execute('SELECT s.created_at, u.email, s.tool, s.input FROM search_logs s JOIN users u ON u.id=s.user_id ORDER BY s.id DESC LIMIT 100')
        logs = cur.fetchall()

    user_rows = ''.join(
        f"<tr><td>{u['id']}</td><td>{u['name']}</td><td>{u['email']}</td><td>{'Yes' if u['is_admin'] else 'No'}</td><td>{u['created_at']}</td></tr>"
        for u in users
    )
    log_rows = ''.join(
        f"<tr><td>{l['created_at']}</td><td>{l['email']}</td><td>{l['tool']}</td><td>{(l['input'] or '')[:80]}</td></tr>"
        for l in logs
    )

    content = f"""
    <h2>Admin Panel</h2>
    <h4 style=\"margin-top: 20px; color: var(--primary);\">Recent Users</h4>
    <table class=\"info-table\"><tr><th>ID</th><th>Name</th><th>Email</th><th>Admin</th><th>Created</th></tr>{user_rows}</table>
    <h4 style=\"margin-top: 20px; color: var(--primary);\">Recent Activity</h4>
    <table class=\"info-table\"><tr><th>Time</th><th>User</th><th>Tool</th><th>Input</th></tr>{log_rows}</table>
    """
    return render_page('Admin', content)

@app.route('/domain', methods=['GET', 'POST'])
@log_tool_usage('domain')
def domain_check():
    result = ""
    if request.method == 'POST':
        domain = request.form['domain']
        try:
            start_time = time.time()
            data = whois.whois(domain)
            created = data.creation_date[0] if isinstance(data.creation_date, list) else data.creation_date
            updated = data.updated_date[0] if isinstance(data.updated_date, list) else data.updated_date
            expires = data.expiration_date[0] if isinstance(data.expiration_date, list) else data.expiration_date
            age_days = (datetime.now() - created).days
            age_years = age_days // 365
            remaining_days = (expires - datetime.now()).days if expires else None
            
            result = f"""
            <div class="result">
                <h3>Domain Information</h3>
                <table class="info-table">
                    <tr>
                        <th>Domain</th>
                        <td>{domain}</td>
                    </tr>
                    <tr>
                        <th>Creation Date</th>
                        <td>{created.strftime('%d-%b-%Y') if created else 'N/A'}</td>
                    </tr>
                    <tr>
                        <th>Last Updated</th>
                        <td>{updated.strftime('%d-%b-%Y') if updated else 'N/A'}</td>
                    </tr>
                    <tr>
                        <th>Expiration Date</th>
                        <td>{expires.strftime('%d-%b-%Y') if expires else 'N/A'}</td>
                    </tr>
                    <tr>
                        <th>Domain Age</th>
                        <td>{f"{age_years} years, {age_days % 365} days" if created else 'N/A'}</td>
                    </tr>
                    <tr>
                        <th>Days Until Expiry</th>
                        <td>{remaining_days if remaining_days else 'N/A'}</td>
                    </tr>
                    <tr>
                        <th>Registrar</th>
                        <td>{data.registrar if data.registrar else 'N/A'}</td>
                    </tr>
                    <tr>
                        <th>Name Servers</th>
                        <td>{', '.join(data.name_servers) if data.name_servers else 'N/A'}</td>
                    </tr>
                </table>
                <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                    Analysis completed in {round(time.time() - start_time, 2)} seconds
                </p>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the domain name and try again.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="domain">Enter Domain Name (without http:// or https://)</label>
            <input type="text" id="domain" name="domain" placeholder="example.com" required>
        </div>
        <button type="submit">Check Domain Age</button>
    </form>
    """
    
    return render_page(
        "Domain Age Checker",
        form,
        result,
        description="Check when a domain was registered and view detailed domain information"
    )

@app.route('/meta', methods=['GET', 'POST'])
@log_tool_usage('meta')
def meta_tags():
    result = ""
    if request.method == 'POST':
        url = request.form['url']
        try:
            if not url.startswith('http'):
                url = 'https://' + url
            
            start_time = time.time()
            headers = {
                'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/91.0.4472.124 Safari/537.36'
            }
            res = requests.get(url, headers=headers, timeout=10)
            soup = BeautifulSoup(res.text, 'html.parser')
            
            # Basic meta tags
            title = soup.title.string if soup.title else "Not found"
            desc = soup.find("meta", attrs={"name": "description"})
            desc = desc["content"] if desc else "Not found"
            keywords = soup.find("meta", attrs={"name": "keywords"})
            keywords = keywords["content"] if keywords else "Not found"
            
            # Open Graph tags
            og_title = soup.find("meta", property="og:title")
            og_title = og_title["content"] if og_title else "Not found"
            og_desc = soup.find("meta", property="og:description")
            og_desc = og_desc["content"] if og_desc else "Not found"
            og_image = soup.find("meta", property="og:image")
            og_image = og_image["content"] if og_image else "Not found"
            og_type = soup.find("meta", property="og:type")
            og_type = og_type["content"] if og_type else "Not found"
            
            # Twitter cards
            twitter_card = soup.find("meta", attrs={"name": "twitter:card"})
            twitter_card = twitter_card["content"] if twitter_card else "Not found"
            twitter_title = soup.find("meta", attrs={"name": "twitter:title"})
            twitter_title = twitter_title["content"] if twitter_title else "Not found"
            twitter_desc = soup.find("meta", attrs={"name": "twitter:description"})
            twitter_desc = twitter_desc["content"] if twitter_desc else "Not found"
            twitter_image = soup.find("meta", attrs={"name": "twitter:image"})
            twitter_image = twitter_image["content"] if twitter_image else "Not found"
            
            # Viewport
            viewport = soup.find("meta", attrs={"name": "viewport"})
            viewport = viewport["content"] if viewport else "Not found"
            
            # Charset
            charset = soup.find("meta", attrs={"charset": True})
            charset = charset["charset"] if charset else "Not found"
            
            # Canonical URL
            canonical = soup.find("link", rel="canonical")
            canonical = canonical["href"] if canonical else "Not found"
            
            # H1 tags (count and first 3)
            h1_tags = soup.find_all('h1')
            h1_count = len(h1_tags)
            h1_examples = [h1.get_text(strip=True) for h1 in h1_tags[:3]]
            
            result = f"""
            <div class="result">
                <h3>Meta Tag Analysis for {url}</h3>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Basic Meta Tags</h4>
                <table class="info-table">
                    <tr>
                        <th>Page Title</th>
                        <td>{title}</td>
                    </tr>
                    <tr>
                        <th>Meta Description</th>
                        <td>{desc}</td>
                    </tr>
                    <tr>
                        <th>Meta Keywords</th>
                        <td>{keywords}</td>
                    </tr>
                    <tr>
                        <th>Viewport</th>
                        <td>{viewport}</td>
                    </tr>
                    <tr>
                        <th>Charset</th>
                        <td>{charset}</td>
                    </tr>
                    <tr>
                        <th>Canonical URL</th>
                        <td>{canonical}</td>
                    </tr>
                </table>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Open Graph Tags</h4>
                <table class="info-table">
                    <tr>
                        <th>og:title</th>
                        <td>{og_title}</td>
                    </tr>
                    <tr>
                        <th>og:description</th>
                        <td>{og_desc}</td>
                    </tr>
                    <tr>
                        <th>og:image</th>
                        <td>{og_image}</td>
                    </tr>
                    <tr>
                        <th>og:type</th>
                        <td>{og_type}</td>
                    </tr>
                </table>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Twitter Card Tags</h4>
                <table class="info-table">
                    <tr>
                        <th>twitter:card</th>
                        <td>{twitter_card}</td>
                    </tr>
                    <tr>
                        <th>twitter:title</th>
                        <td>{twitter_title}</td>
                    </tr>
                    <tr>
                        <th>twitter:description</th>
                        <td>{twitter_desc}</td>
                    </tr>
                    <tr>
                        <th>twitter:image</th>
                        <td>{twitter_image}</td>
                    </tr>
                </table>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Heading Structure</h4>
                <table class="info-table">
                    <tr>
                        <th>H1 Count</th>
                        <td>{h1_count}</td>
                    </tr>
                    <tr>
                        <th>First 3 H1 Tags</th>
                        <td>
                            <ul style="margin-left: 20px;">
                                {''.join(f'<li>{h1}</li>' for h1 in h1_examples)}
                            </ul>
                        </td>
                    </tr>
                </table>
                
                <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                    Analysis completed in {round(time.time() - start_time, 2)} seconds
                </p>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the URL and try again. Make sure the website is accessible.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="url">Enter Website URL</label>
            <input type="url" id="url" name="url" placeholder="https://example.com" required>
        </div>
        <button type="submit">Analyze Meta Tags</button>
    </form>
    """
    
    return render_page(
        "Meta Tag Analyzer",
        form,
        result,
        description="Analyze meta tags including title, description, Open Graph, and Twitter Card tags"
    )

@app.route('/ssl', methods=['GET', 'POST'])
@tool_access_required('ssl_check')
@log_tool_usage('ssl')
def ssl_check():
    result = ""
    if request.method == 'POST':
        domain = request.form['domain']
        if domain.startswith('http'):
            domain = domain.replace('http://', '').replace('https://', '').split('/')[0]
        try:
            start_time = time.time()
            ctx = ssl.create_default_context()
            with socket.create_connection((domain, 443), timeout=5) as sock:
                with ctx.wrap_socket(sock, server_hostname=domain) as ssock:
                    cert = ssock.getpeercert()
                    
                    # Parse certificate dates
                    expiry = datetime.strptime(cert['notAfter'], '%b %d %H:%M:%S %Y %Z')
                    valid_from = datetime.strptime(cert['notBefore'], '%b %d %H:%M:%S %Y %Z')
                    valid_days = (expiry - datetime.utcnow()).days
                    total_valid_days = (expiry - valid_from).days
                    
                    # Get issuer information
                    issuer = dict(x[0] for x in cert['issuer']).get('O', 'Unknown')
                    
                    # Get subject information
                    subject = dict(x[0] for x in cert['subject']).get('CN', domain)
                    
                    # Get SANs if available
                    sans = []
                    for ext in cert.get('subjectAltName', []):
                        sans.append(ext[1])
                    
                    result = f"""
                    <div class="result">
                        <h3>SSL Certificate Details for {domain}</h3>
                        <table class="info-table">
                            <tr>
                                <th>Domain</th>
                                <td>{domain}</td>
                            </tr>
                            <tr>
                                <th>Issued To (CN)</th>
                                <td>{subject}</td>
                            </tr>
                            <tr>
                                <th>Issued By</th>
                                <td>{issuer}</td>
                            </tr>
                            <tr>
                                <th>Valid From</th>
                                <td>{valid_from.strftime('%d-%b-%Y')}</td>
                            </tr>
                            <tr>
                                <th>Valid Until</th>
                                <td>{expiry.strftime('%d-%b-%Y')}</td>
                            </tr>
                            <tr>
                                <th>Days Remaining</th>
                                <td>{valid_days} ({(valid_days/total_valid_days)*100:.1f}% of total validity)</td>
                            </tr>
                            <tr>
                                <th>Total Validity Period</th>
                                <td>{total_valid_days} days</td>
                            </tr>
                            <tr>
                                <th>Certificate Valid</th>
                                <td>{'Yes ✅' if valid_days > 0 else 'No ❌'}</td>
                            </tr>
                            <tr>
                                <th>Signature Algorithm</th>
                                <td>{cert.get('signatureAlgorithm', 'N/A')}</td>
                            </tr>
                            <tr>
                                <th>Subject Alternative Names</th>
                                <td>{', '.join(sans) if sans else 'None'}</td>
                            </tr>
                        </table>
                        <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                            Analysis completed in {round(time.time() - start_time, 2)} seconds
                        </p>
                    </div>
                    """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">This might mean the domain doesn't have an SSL certificate or it's not properly configured.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="domain">Enter Domain Name (with or without https://)</label>
            <input type="text" id="domain" name="domain" placeholder="example.com" required>
        </div>
        <button type="submit">Check SSL Certificate</button>
    </form>
    """
    
    return render_page(
        "SSL Certificate Checker",
        form,
        result,
        description="Verify SSL certificate validity, expiration date, and other details"
    )

@app.route('/status', methods=['GET', 'POST'])
@tool_access_required('status_code')
@log_tool_usage('status')
def status_code():
    result = ""
    if request.method == 'POST':
        url = request.form['url']
        method = request.form.get('method', 'GET')
        try:
            if not url.startswith("http"):
                url = "https://" + url
            
            start_time = time.time()
            headers = {
                'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/91.0.4472.124 Safari/537.36'
            }
            
            # Allow choosing HTTP method
            if method == 'HEAD':
                res = requests.head(url, headers=headers, timeout=10, allow_redirects=True, verify=certifi.where())
            else:
                res = requests.get(url, headers=headers, timeout=10, allow_redirects=True, verify=certifi.where())
            
            # Get redirect chain if any
            redirect_chain = []
            if res.history:
                for resp in res.history:
                    redirect_chain.append({
                        'url': resp.url,
                        'status': resp.status_code,
                        'reason': resp.reason
                    })
            
            # Get final URL after redirects
            final_url = res.url
            
            # Get response headers
            response_headers = "\n".join([f"{k}: {v}" for k, v in res.headers.items()])
            
            # Get server info
            server = res.headers.get('Server', 'Not specified')
            
            # Get content type
            content_type = res.headers.get('Content-Type', 'Not specified')
            
            # Get content length
            content_length = res.headers.get('Content-Length', 'Not specified')
            
            # Get X-Powered-By if exists
            powered_by = res.headers.get('X-Powered-By', 'Not specified')
            
            redirect_table = ""
            if redirect_chain:
                redirect_rows = []
                for i, r in enumerate(redirect_chain):
                    redirect_rows.append(f'<tr><td>{i+1}</td><td>{r["status"]} {r["reason"]}</td><td>{r["url"]}</td></tr>')
                redirect_rows.append(f'<tr><td>{len(redirect_chain)+1}</td><td>{res.status_code} {res.reason}</td><td>{final_url}</td></tr>')
                
                redirect_table = f"""
                <h4 style="margin-top: 20px; color: var(--primary);">Redirect Chain ({len(redirect_chain)} redirects)</h4>
                <table class="info-table">
                    <tr>
                        <th>#</th>
                        <th>Status Code</th>
                        <th>URL</th>
                    </tr>
                    {''.join(redirect_rows)}
                </table>
                """
            
            result = f"""
            <div class="result">
                <h3>HTTP Response for {url}</h3>
                <table class="info-table">
                    <tr>
                        <th>Requested URL</th>
                        <td>{url}</td>
                    </tr>
                    <tr>
                        <th>Final URL</th>
                        <td>{final_url}</td>
                    </tr>
                    <tr>
                        <th>HTTP Method</th>
                        <td>{method}</td>
                    </tr>
                    <tr>
                        <th>Status Code</th>
                        <td>{res.status_code} - {res.reason}</td>
                    </tr>
                    <tr>
                        <th>Server</th>
                        <td>{server}</td>
                    </tr>
                    <tr>
                        <th>Content Type</th>
                        <td>{content_type}</td>
                    </tr>
                    <tr>
                        <th>Content Length</th>
                        <td>{content_length}</td>
                    </tr>
                    <tr>
                        <th>X-Powered-By</th>
                        <td>{powered_by}</td>
                    </tr>
                    <tr>
                        <th>Response Time</th>
                        <td>{round(res.elapsed.total_seconds(), 3)} seconds</td>
                    </tr>
                </table>
                
                {redirect_table}
                
                <h4 style="margin-top: 20px; color: var(--primary);">Response Headers</h4>
                <pre style="background: var(--card-bg); padding: 15px; border-radius: 5px; overflow-x: auto;">{response_headers}</pre>
                
                <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                    Analysis completed in {round(time.time() - start_time, 2)} seconds
                </p>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">This might mean the URL is incorrect or the server is not responding.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="url">Enter Website URL</label>
            <input type="url" id="url" name="url" placeholder="https://example.com" required>
        </div>
        <div class="form-group">
            <label for="method">HTTP Method</label>
            <select id="method" name="method">
                <option value="GET">GET</option>
                <option value="HEAD">HEAD</option>
            </select>
        </div>
        <button type="submit">Check Status Code</button>
    </form>
    """
    
    return render_page(
        "HTTP Status Code Checker",
        form,
        result,
        description="Check HTTP status code, redirect chain, and response headers for any URL"
    )

@app.route('/backlinks', methods=['GET', 'POST'])
@log_tool_usage('backlinks')
def backlink_checker():
    result = ""
    if request.method == 'POST':
        domain = request.form['domain']
        try:
            start_time = time.time()
            
            # Get actual backlinks by analyzing the page's external links
            if not domain.startswith('http'):
                url = 'https://' + domain
            else:
                url = domain
            
            try:
                response = requests.get(url, timeout=10)
                soup = BeautifulSoup(response.text, 'html.parser')
                
                # Find all external links
                external_links = []
                for link in soup.find_all('a', href=True):
                    href = link['href']
                    if href.startswith('http') and domain not in href:
                        external_links.append({
                            'url': href,
                            'anchor': link.text.strip(),
                            'type': 'nofollow' if 'nofollow' in link.get('rel', []) else 'dofollow'
                        })
                
                # Calculate stats
                total_backlinks = len(external_links)
                dofollow_links = len([b for b in external_links if b['type'] == 'dofollow'])
                anchor_distribution = Counter(b['anchor'] for b in external_links)
                
                result = f"""
                <div class="result">
                    <h3>Outbound Link Analysis for {domain}</h3>
                    
                    <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; margin-bottom: 20px;">
                        <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                            <div style="font-size: 0.9rem; color: var(--text-light);">Total Outbound Links</div>
                            <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{total_backlinks}</div>
                        </div>
                        <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                            <div style="font-size: 0.9rem; color: var(--text-light);">DoFollow Links</div>
                            <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{dofollow_links}</div>
                        </div>
                    </div>
                    
                    <h4 style="margin-top: 20px; color: var(--primary);">Anchor Text Distribution</h4>
                    <table class="info-table">
                        <tr>
                            <th>Anchor Text</th>
                            <th>Count</th>
                        </tr>
                        {''.join(
                            f'<tr><td>{anchor if anchor else "[empty]"}</td><td>{count}</td></tr>'
                            for anchor, count in anchor_distribution.most_common(10))
                        }
                    </table>
                    
                    <h4 style="margin-top: 20px; color: var(--primary);">Sample Outbound Links</h4>
                    <table class="info-table">
                        <tr>
                            <th>Destination URL</th>
                            <th>Anchor Text</th>
                            <th>Type</th>
                        </tr>
                        {''.join(
                            f'<tr><td><a href="{b["url"]}" target="_blank">{b["url"][:50]}...</a></td><td>{b["anchor"][:30] if b["anchor"] else "[empty]"}</td><td>{b["type"]}</td></tr>'
                            for b in external_links[:10])
                        }
                    </table>
                    
                    <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                        <h4 style="color: var(--success); margin-top: 0;">SEO Recommendations</h4>
                        <ul style="margin-left: 20px;">
                            <li>Ensure important outbound links are dofollow</li>
                            <li>Use descriptive anchor texts for all links</li>
                            <li>Avoid empty anchor texts (like images without alt text)</li>
                            <li>Consider nofollow for untrusted external links</li>
                        </ul>
                    </div>
                    
                    <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                        Analysis completed in {round(time.time() - start_time, 2)} seconds
                    </p>
                </div>
                """
            except requests.exceptions.RequestException:
                result = f"""
                <div class="error">
                    <i class="fas fa-exclamation-circle"></i> Error: Could not fetch the website
                    <p style="margin-top: 10px;">Please check if the domain is correct and accessible.</p>
                </div>
                """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the domain name and try again.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="domain">Enter Domain Name (with or without https://)</label>
            <input type="text" id="domain" name="domain" placeholder="example.com" required>
        </div>
        <button type="submit">Analyze Outbound Links</button>
    </form>
    <p style="margin-top: 10px; color: var(--text-light); font-size: 0.9rem;">
        Note: This analyzes outbound links from the homepage. For comprehensive backlink analysis, you would need to crawl the entire site.
    </p>
    """
    
    return render_page(
        "Link Analysis",
        form,
        result,
        description="Analyze outbound links and their SEO characteristics"
    )

@app.route('/speed', methods=['GET', 'POST'])
@log_tool_usage('speed')
def page_speed():
    result = ""
    if request.method == 'POST':
        url = request.form['url']
        try:
            if not url.startswith("http"):
                url = "https://" + url
            
            start_time = time.time()
            
            # Perform actual speed test by making requests
            try:
                response = requests.get(url, timeout=10)
                load_time = response.elapsed.total_seconds()
                page_size_kb = len(response.content) / 1024
                headers = response.headers
                
                # Calculate performance score based on real metrics
                performance_score = max(10, min(100, 100 - (load_time * 10)))
                if page_size_kb > 2000:
                    performance_score -= 20
                elif page_size_kb > 1000:
                    performance_score -= 10
                
                # Check for common optimizations
                optimizations = {
                    'gzip': headers.get('Content-Encoding', '') == 'gzip',
                    'caching': 'Cache-Control' in headers,
                    'image_optimization': True,  # Will check later
                    'minified': True  # Will check later
                }
                
                # Analyze images in the page
                soup = BeautifulSoup(response.text, 'html.parser')
                images = soup.find_all('img')
                image_analysis = []
                optimized_images = 0
                for img in images[:5]:  # Check first 5 images
                    src = img.get('src', '')
                    if src:
                        if src.endswith(('.jpg', '.jpeg', '.png')):
                            image_analysis.append(f"{src.split('/')[-1]} (consider WebP)")
                        elif src.endswith('.webp'):
                            optimized_images += 1
                            image_analysis.append(f"{src.split('/')[-1]} (optimized)")
                
                optimizations['image_optimization'] = (optimized_images / len(images)) > 0.5 if images else True
                
                # Check for minified CSS/JS
                scripts = soup.find_all('script')
                styles = soup.find_all('style')
                minified_resources = 0
                for script in scripts:
                    if script.get('src', '').endswith('.min.js'):
                        minified_resources += 1
                for style in styles:
                    if style.get('href', '').endswith('.min.css'):
                        minified_resources += 1
                
                optimizations['minified'] = minified_resources > 0
                
                # Generate recommendations
                recommendations = []
                if load_time > 3:
                    recommendations.append("Optimize server response time (current: {:.2f}s)".format(load_time))
                if page_size_kb > 2000:
                    recommendations.append("Reduce page size (current: {:.1f} KB)".format(page_size_kb))
                if not optimizations['gzip']:
                    recommendations.append("Enable Gzip compression")
                if not optimizations['caching']:
                    recommendations.append("Implement caching headers")
                if not optimizations['image_optimization']:
                    recommendations.append("Optimize images (convert to WebP)")
                if not optimizations['minified']:
                    recommendations.append("Minify CSS and JavaScript")
                
                result = f"""
                <div class="result">
                    <h3>Page Speed Analysis for {url}</h3>
                    
                    <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; margin-bottom: 20px;">
                        <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                            <div style="font-size: 0.9rem; color: var(--text-light);">Load Time</div>
                            <div style="font-size: 1.8rem; font-weight: bold; color: {"var(--danger)" if load_time > 3 else "var(--success)"};">{load_time:.2f}s</div>
                        </div>
                        <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                            <div style="font-size: 0.9rem; color: var(--text-light);">Page Size</div>
                            <div style="font-size: 1.8rem; font-weight: bold; color: {"var(--danger)" if page_size_kb > 2000 else "var(--success)"};">{page_size_kb:.1f} KB</div>
                        </div>
                        <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                            <div style="font-size: 0.9rem; color: var(--text-light);">Performance</div>
                            <div style="font-size: 1.8rem; font-weight: bold; color: {"var(--success)" if performance_score >= 80 else "var(--warning)" if performance_score >= 50 else "var(--danger)"};">{performance_score:.0f}/100</div>
                        </div>
                    </div>
                    
                    <h4 style="margin-top: 20px; color: var(--primary);">Optimization Status</h4>
                    <table class="info-table">
                        <tr>
                            <th>Feature</th>
                            <th>Status</th>
                        </tr>
                        <tr>
                            <td>Gzip Compression</td>
                            <td>{"✅ Enabled" if optimizations['gzip'] else "❌ Disabled"}</td>
                        </tr>
                        <tr>
                            <td>Caching Headers</td>
                            <td>{"✅ Enabled" if optimizations['caching'] else "❌ Disabled"}</td>
                        </tr>
                        <tr>
                            <td>Image Optimization</td>
                            <td>{"✅ Good" if optimizations['image_optimization'] else "❌ Needs improvement"}</td>
                        </tr>
                        <tr>
                            <td>Minified Resources</td>
                            <td>{"✅ Detected" if optimizations['minified'] else "❌ Not detected"}</td>
                        </tr>
                    </table>
                    
                    {f'''
                    <h4 style="margin-top: 20px; color: var(--primary);">Image Analysis</h4>
                    <ul style="margin-left: 20px;">
                        {''.join(f'<li>{img}</li>' for img in image_analysis)}
                    </ul>
                    ''' if image_analysis else ''}
                    
                    <h4 style="margin-top: 20px; color: var(--primary);">Recommendations</h4>
                    <ul style="margin-left: 20px;">
                        {''.join(f'<li>{rec}</li>' for rec in recommendations)}
                    </ul>
                    
                    <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                        Analysis completed in {round(time.time() - start_time, 2)} seconds
                    </p>
                </div>
                """
            except requests.exceptions.RequestException as e:
                result = f"""
                <div class="error">
                    <i class="fas fa-exclamation-circle"></i> Error: Could not fetch the URL
                    <p style="margin-top: 10px;">{str(e)}</p>
                </div>
                """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the URL and try again.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="url">Enter Website URL</label>
            <input type="url" id="url" name="url" placeholder="https://example.com" required>
        </div>
        <button type="submit">Analyze Page Speed</button>
    </form>
    """
    
    return render_page(
        "Page Speed Analysis",
        form,
        result,
        description="Real page speed analysis based on actual HTTP requests"
    )

@app.route('/keywords', methods=['GET', 'POST'])
@log_tool_usage('keywords')
def keyword_density():
    result = ""
    if request.method == 'POST':
        url = request.form['url']
        try:
            if not url.startswith("http"):
                url = "https://" + url
            
            start_time = time.time()
            
            # Fetch and analyze the actual page content
            try:
                response = requests.get(url, timeout=10)
                soup = BeautifulSoup(response.text, 'html.parser')
                
                # Remove unwanted elements
                for element in soup(["script", "style", "nav", "footer", "header", "iframe"]):
                    element.decompose()
                
                # Get clean text
                text = ' '.join(soup.stripped_strings)
                
                # Tokenize and clean words
                words = word_tokenize(text.lower())
                stop_words = set(stopwords.words('english'))
                words = [word for word in words if word.isalpha() and word not in stop_words and len(word) > 2]
                
                # Calculate word frequencies
                freq = Counter(words)
                total_words = len(words)
                
                # Get top keywords with density
                top_keywords = []
                for word, count in freq.most_common(30):
                    density = (count / total_words) * 100
                    top_keywords.append({
                        "word": word,
                        "count": count,
                        "density": density
                    })
                
                # Get meta keywords for comparison
                meta_keywords = soup.find("meta", attrs={"name": "keywords"})
                meta_keywords = [kw.strip().lower() for kw in meta_keywords["content"].split(",")] if meta_keywords else []
                
                # Check which top keywords are in meta keywords
                for kw in top_keywords:
                    kw["in_meta"] = kw["word"] in meta_keywords
                
                # Extract noun phrases
                sentences = sent_tokenize(text)
                noun_phrases = []
                grammar = r"NP: {<DT>?<JJ>*<NN.*>+}"
                cp = nltk.RegexpParser(grammar)
                
                for sent in sentences[:20]:  # Limit to first 20 sentences for performance
                    words = word_tokenize(sent)
                    tagged = nltk.pos_tag(words)
                    tree = cp.parse(tagged)
                    for subtree in tree.subtrees():
                        if subtree.label() == 'NP':
                            noun_phrases.append(' '.join(word for word, tag in subtree.leaves()))
                
                phrase_freq = Counter(noun_phrases)
                
                result = f"""
                <div class="result">
                    <h3>Keyword Analysis for {url}</h3>
                    
                    <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; margin-bottom: 20px;">
                        <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                            <div style="font-size: 0.9rem; color: var(--text-light);">Total Keywords</div>
                            <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{total_words}</div>
                        </div>
                        <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                            <div style="font-size: 0.9rem; color: var(--text-light);">Unique Keywords</div>
                            <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{len(freq)}</div>
                        </div>
                        <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                            <div style="font-size: 0.9rem; color: var(--text-light);">Meta Keywords</div>
                            <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{len(meta_keywords)}</div>
                        </div>
                    </div>
                    
                    <h4 style="margin-top: 20px; color: var(--primary);">Top 20 Keywords by Density</h4>
                    <table class="info-table">
                        <tr>
                            <th>Keyword</th>
                            <th>Count</th>
                            <th>Density</th>
                            <th>In Meta Tags</th>
                        </tr>
                        {''.join(
                            f'<tr><td>{kw["word"]}</td><td>{kw["count"]}</td><td>{kw["density"]:.2f}%</td><td>{"✅" if kw["in_meta"] else "❌"}</td></tr>'
                            for kw in top_keywords[:20])
                        }
                    </table>
                    
                    <h4 style="margin-top: 20px; color: var(--primary);">Key Phrases</h4>
                    <div class="keyword-list">
                        {''.join(
                            f'<div class="keyword-item" style="font-size: {min(1 + math.log(count), 1.5)}rem;">{phrase}</div>'
                            for phrase, count in phrase_freq.most_common(15))
                        }
                    </div>
                    
                    <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                        <h4 style="color: var(--success); margin-top: 0;">SEO Recommendations</h4>
                        <ul style="margin-left: 20px;">
                            <li>Include your top keywords in headings (H1-H3) and meta tags</li>
                            <li>Use keyword phrases naturally in your content</li>
                            <li>Ensure keyword density stays between 0.5% and 2.5%</li>
                            <li>Add missing keywords to your meta keywords tag</li>
                        </ul>
                    </div>
                    
                    <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                        Analysis completed in {round(time.time() - start_time, 2)} seconds
                    </p>
                </div>
                """
            except requests.exceptions.RequestException as e:
                result = f"""
                <div class="error">
                    <i class="fas fa-exclamation-circle"></i> Error: Could not fetch the URL
                    <p style="margin-top: 10px;">{str(e)}</p>
                </div>
                """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the URL and try again.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="url">Enter Website URL</label>
            <input type="url" id="url" name="url" placeholder="https://example.com" required>
        </div>
        <button type="submit">Analyze Keywords</button>
    </form>
    """
    
    return render_page(
        "Keyword Analysis",
        form,
        result,
        description="Real keyword analysis using NLP techniques"
    )

@app.route('/grammar', methods=['GET', 'POST'])
@log_tool_usage('grammar')
def grammar_check():
    result = ""
    if request.method == 'POST':
        text = request.form['text']
        try:
            start_time = time.time()
            
            # Tokenize and analyze the text
            words = word_tokenize(text)
            sentences = sent_tokenize(text)
            
            # Count stats
            word_count = len(words)
            sentence_count = len(sentences)
            char_count = len(text)
            avg_word_length = sum(len(word) for word in words) / word_count if word_count > 0 else 0
            avg_sentence_length = word_count / sentence_count if sentence_count > 0 else 0
            
            # Calculate readability scores
            # Flesch Reading Ease
            if sentence_count > 0 and word_count > 0:
                syllables = sum([len(re.findall(r'[aeiouy]+', word.lower())) for word in words])
                flesch = max(0, min(100, 206.835 - (1.015 * avg_sentence_length) - (84.6 * (syllables / word_count))))

            else:
                flesch = 0
            
            # Grade level
            if flesch >= 90:
                grade_level = "5th grade"
            elif flesch >= 80:
                grade_level = "6th grade"
            elif flesch >= 70:
                grade_level = "7th grade"
            elif flesch >= 60:
                grade_level = "8th-9th grade"
            elif flesch >= 50:
                grade_level = "10th-12th grade"
            elif flesch >= 30:
                grade_level = "College"
            else:
                grade_level = "College graduate"
            
            # Check for common errors
            issues = []
            
            # Spelling (basic check)
            common_misspellings = {
                'recieve': 'receive',
                'seperate': 'separate',
                'definately': 'definitely',
                'occured': 'occurred',
                'untill': 'until'
            }
            
            for wrong, correct in common_misspellings.items():
                if wrong in text.lower():
                    issues.append({
                        "type": "Spelling",
                        "message": f"Possible misspelling: '{wrong}' should be '{correct}'",
                        "severity": "error"
                    })
            
            # Grammar checks
            # Passive voice
            passive_phrases = re.findall(r'\b(am|are|were|being|is|been|was|be)\b\s+\w+ed\b', text, re.IGNORECASE)
            if passive_phrases:
                issues.append({
                    "type": "Passive Voice",
                    "message": f"Passive voice detected ({len(passive_phrases)} instances). Consider using active voice.",
                    "severity": "warning"
                })
            
            # Repeated words
            repeated_words = re.findall(r'\b(\w+)\b\s+\b\1\b', text, re.IGNORECASE)
            if repeated_words:
                issues.append({
                    "type": "Repeated Words",
                    "message": f"Repeated words detected ({len(repeated_words)} instances).",
                    "severity": "warning"
                })
            
            # Sentence length
            long_sentences = [sent for sent in sentences if len(word_tokenize(sent)) > 25]
            if long_sentences:
                issues.append({
                    "type": "Long Sentences",
                    "message": f"Long sentences detected ({len(long_sentences)} over 25 words). Consider breaking them up.",
                    "severity": "warning"
                })
            
            # Punctuation at end
            if text and text[-1] not in ['.', '!', '?']:
                issues.append({
                    "type": "Punctuation",
                    "message": "Text doesn't end with proper punctuation (., !, or ?).",
                    "severity": "error"
                })
            
            result = f"""
            <div class="result">
                <h3>Grammar and Readability Analysis</h3>
                
                <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; margin-bottom: 20px;">
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Word Count</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{word_count}</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Readability</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: {"var(--success)" if flesch >= 70 else "var(--warning)" if flesch >= 50 else "var(--danger)"};">{int(flesch)}/100</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Grade Level</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{grade_level}</div>
                    </div>
                </div>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Text Statistics</h4>
                <table class="info-table">
                    <tr>
                        <th>Metric</th>
                        <th>Value</th>
                    </tr>
                    <tr>
                        <td>Characters</td>
                        <td>{char_count}</td>
                    </tr>
                    <tr>
                        <td>Sentences</td>
                        <td>{sentence_count}</td>
                    </tr>
                    <tr>
                        <td>Average Word Length</td>
                        <td>{avg_word_length:.1f} characters</td>
                    </tr>
                    <tr>
                        <td>Average Sentence Length</td>
                        <td>{avg_sentence_length:.1f} words</td>
                    </tr>
                </table>
                
                {f'''
                <h4 style="margin-top: 20px; color: var(--primary);">Detected Issues</h4>
                <table class="info-table">
                    <tr>
                        <th>Type</th>
                        <th>Message</th>
                        <th>Severity</th>
                    </tr>
                    {''.join(
                        f'<tr><td>{issue["type"]}</td><td>{issue["message"]}</td><td><span style="color: {"var(--danger)" if issue["severity"] == "error" else "var(--warning)"}">{issue["severity"].title()}</span></td></tr>'
                        for issue in issues)
                    }
                </table>
                ''' if issues else '''
                <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                    <i class="fas fa-check-circle" style="color: var(--success);"></i> No major issues detected in your text.
                </div>
                '''}
                
                <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                    <h4 style="color: var(--success); margin-top: 0;">Enhanced Text</h4>
                    <pre style="white-space: pre-wrap; background: var(--card-bg); padding: 15px; border-radius: 5px;">{text.capitalize() if not text[0].isupper() else text}{"." if not any(text.endswith(p) for p in ['.', '!', '?']) else ""}</pre>
                </div>
                
                <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                    <h4 style="color: var(--success); margin-top: 0;">Writing Tips</h4>
                    <ul style="margin-left: 20px;">
                        <li>Keep sentences under 20 words for better readability</li>
                        <li>Use active voice instead of passive voice when possible</li>
                        <li>Read your text aloud to catch awkward phrasing</li>
                        <li>Use shorter words when possible without losing meaning</li>
                        <li>Break long paragraphs into smaller ones (3-4 sentences)</li>
                    </ul>
                </div>
                
                <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                    Analysis completed in {round(time.time() - start_time, 2)} seconds
                </p>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please try again with different text.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="text">Enter Text to Check</label>
            <textarea id="text" name="text" placeholder="Enter your text here..." required></textarea>
        </div>
        <button type="submit">Analyze Text</button>
    </form>
    """
    
    return render_page(
        "Grammar Checker",
        form,
        result,
        description="Check your text for grammar, spelling, and readability issues"
    )

@app.route('/social', methods=['GET', 'POST'])
@log_tool_usage('social')
def social_preview():
    result = ""
    if request.method == 'POST':
        url = request.form['url']
        try:
            if not url.startswith('http'):
                url = 'https://' + url
            
            start_time = time.time()
            headers = {
                'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/91.0.4472.124 Safari/537.36'
            }
            res = requests.get(url, headers=headers, timeout=10)
            soup = BeautifulSoup(res.text, 'html.parser')
            
            # Get Open Graph tags
            og_title = soup.find("meta", property="og:title")
            og_title = og_title["content"] if og_title else soup.title.string if soup.title else url
            
            og_description = soup.find("meta", property="og:description")
            og_description = og_description["content"] if og_description else "No description available"
            
            og_image = soup.find("meta", property="og:image")
            og_image = og_image["content"] if og_image else ""
            
            og_url = soup.find("meta", property="og:url")
            og_url = og_url["content"] if og_url else url
            
            # Get Twitter card tags
            twitter_card = soup.find("meta", attrs={"name": "twitter:card"})
            twitter_card = twitter_card["content"] if twitter_card else "summary"
            
            twitter_title = soup.find("meta", attrs={"name": "twitter:title"})
            twitter_title = twitter_title["content"] if twitter_title else og_title
            
            twitter_description = soup.find("meta", attrs={"name": "twitter:description"})
            twitter_description = twitter_description["content"] if twitter_description else og_description
            
            twitter_image = soup.find("meta", attrs={"name": "twitter:image"})
            twitter_image = twitter_image["content"] if twitter_image else og_image
            
            # Get domain name
            domain = urlparse(url).netloc
            
            result = f"""
            <div class="result">
                <h3>Social Media Preview for {url}</h3>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Facebook/LinkedIn Preview</h4>
                <div class="social-preview">
                    {f'<div class="social-preview-image"><img src="{og_image}" style="max-width: 100%; max-height: 260px; object-fit: cover;"></div>' if og_image else '<div class="social-preview-image"><i class="fas fa-image" style="font-size: 3rem;"></i><p>No image available</p></div>'}
                    <div class="social-preview-content">
                        <div class="social-preview-domain">{domain}</div>
                        <div class="social-preview-title">{og_title[:60] + '...' if len(og_title) > 60 else og_title}</div>
                        <div class="social-preview-description">{og_description[:150] + '...' if len(og_description) > 150 else og_description}</div>
                    </div>
                </div>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Twitter Preview</h4>
                <div class="social-preview" style="max-width: 500px;">
                    {f'<div class="social-preview-image"><img src="{twitter_image}" style="max-width: 100%; max-height: 260px; object-fit: cover;"></div>' if twitter_image else '<div class="social-preview-image"><i class="fas fa-image" style="font-size: 3rem;"></i><p>No image available</p></div>'}
                    <div class="social-preview-content">
                        <div class="social-preview-domain">{domain}</div>
                        <div class="social-preview-title">{twitter_title[:60] + '...' if len(twitter_title) > 60 else twitter_title}</div>
                        <div class="social-preview-description">{twitter_description[:150] + '...' if len(twitter_description) > 150 else twitter_description}</div>
                    </div>
                </div>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Social Media Tags</h4>
                <table class="info-table">
                    <tr>
                        <th>Tag</th>
                        <th>Content</th>
                    </tr>
                    <tr>
                        <td>og:title</td>
                        <td>{og_title}</td>
                    </tr>
                    <tr>
                        <td>og:description</td>
                        <td>{og_description}</td>
                    </tr>
                    <tr>
                        <td>og:image</td>
                        <td>{og_image if og_image else 'Not found'}</td>
                    </tr>
                    <tr>
                        <td>og:url</td>
                        <td>{og_url}</td>
                    </tr>
                    <tr>
                        <td>twitter:card</td>
                        <td>{twitter_card}</td>
                    </tr>
                    <tr>
                        <td>twitter:title</td>
                        <td>{twitter_title}</td>
                    </tr>
                    <tr>
                        <td>twitter:description</td>
                        <td>{twitter_description}</td>
                    </tr>
                    <tr>
                        <td>twitter:image</td>
                        <td>{twitter_image if twitter_image else 'Not found'}</td>
                    </tr>
                </table>
                
                <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                    <h4 style="color: var(--success); margin-top: 0;">Recommendations</h4>
                    <ul style="margin-left: 20px;">
                        <li>Ensure all Open Graph and Twitter Card tags are present</li>
                        <li>Use images with 1200x630 pixels for optimal display</li>
                        <li>Keep titles under 60 characters and descriptions under 150 characters</li>
                        <li>Test your previews using <a href="https://developers.facebook.com/tools/debug/" target="_blank">Facebook Sharing Debugger</a> and <a href="https://cards-dev.twitter.com/validator" target="_blank">Twitter Card Validator</a></li>
                    </ul>
                </div>
                
                <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                    Analysis completed in {round(time.time() - start_time, 2)} seconds
                </p>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the URL and try again. Make sure the website is accessible.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="url">Enter Website URL</label>
            <input type="url" id="url" name="url" placeholder="https://example.com" required>
        </div>
        <button type="submit">Generate Social Preview</button>
    </form>
    """
    
    return render_page(
        "Social Media Preview",
        form,
        result,
        description="Preview how your website will appear when shared on social media platforms"
    )

@app.route('/age', methods=['GET', 'POST'])
def age_calculator():
    result = ""
    if request.method == 'POST':
        birth_date = request.form['birth_date']
        end_date = request.form.get('end_date', '')
        
        try:
            birth_date = datetime.strptime(birth_date, '%Y-%m-%d')
            end_date = datetime.strptime(end_date, '%Y-%m-%d') if end_date else datetime.now()
            
            # Calculate age
            age_years = end_date.year - birth_date.year
            age_months = end_date.month - birth_date.month
            age_days = end_date.day - birth_date.day
            
            # Adjust for negative months or days
            if age_days < 0:
                age_months -= 1
                # Get last day of previous month
                if end_date.month == 1:
                    last_day = 31  # December has 31 days
                else:
                    last_day = (datetime(end_date.year, end_date.month, 1) - timedelta(days=1)).day
                age_days += last_day
            
            if age_months < 0:
                age_years -= 1
                age_months += 12
            
            # Calculate total days
            total_days = (end_date - birth_date).days
            
            # Calculate next birthday
            next_birthday = datetime(end_date.year, birth_date.month, birth_date.day)
            if next_birthday < end_date:
                next_birthday = datetime(end_date.year + 1, birth_date.month, birth_date.day)
            days_until_birthday = (next_birthday - end_date).days
            
            # Calculate in different units
            total_months = age_years * 12 + age_months
            total_weeks = total_days // 7
            total_hours = total_days * 24
            
            result = f"""
            <div class="result">
                <h3>Age Calculation Results</h3>
                
                <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; margin-bottom: 20px;">
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Age</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{age_years} years, {age_months} months, {age_days} days</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Total Days</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{total_days}</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Next Birthday</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{days_until_birthday} days</div>
                    </div>
                </div>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Detailed Breakdown</h4>
                <table class="info-table">
                    <tr>
                        <th>Measurement</th>
                        <th>Value</th>
                    </tr>
                    <tr>
                        <td>Years</td>
                        <td>{age_years}</td>
                    </tr>
                    <tr>
                        <td>Months</td>
                        <td>{total_months}</td>
                    </tr>
                    <tr>
                        <td>Weeks</td>
                        <td>{total_weeks}</td>
                    </tr>
                    <tr>
                        <td>Days</td>
                        <td>{total_days}</td>
                    </tr>
                    <tr>
                        <td>Hours</td>
                        <td>{total_hours}</td>
                    </tr>
                    <tr>
                        <td>Next Birthday</td>
                        <td>{next_birthday.strftime('%B %d, %Y')}</td>
                    </tr>
                </table>
                
                <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                    <h4 style="color: var(--success); margin-top: 0;">Interesting Facts</h4>
                    <ul style="margin-left: 20px;">
                        <li>You've lived through {math.floor(age_years / 4)} leap years</li>
                        <li>Your age in seconds: {total_days * 24 * 60 * 60:,}</li>
                        <li>You were born on a {birth_date.strftime('%A')}</li>
                        <li>Your birthstone is {get_birthstone(birth_date.month)}</li>
                    </ul>
                </div>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the dates and try again. Format should be YYYY-MM-DD.</p>
            </div>
            """
    
    today = datetime.now().strftime('%Y-%m-%d')
    form = f"""
    <form method="POST">
        <div class="form-group">
            <label for="birth_date">Birth Date</label>
            <input type="date" id="birth_date" name="birth_date" max="{today}" required>
        </div>
        <div class="form-group">
            <label for="end_date">Calculate Age As Of (leave blank for today)</label>
            <input type="date" id="end_date" name="end_date" max="{today}">
        </div>
        <button type="submit">Calculate Age</button>
    </form>
    """
    
    return render_page(
        "Age Calculator",
        form,
        result,
        description="Calculate age from birth date to current or specific date"
    )

@app.route('/emi', methods=['GET', 'POST'])
def emi_calculator():
    result = ""
    if request.method == 'POST':
        try:
            principal = float(request.form['principal'])
            rate = float(request.form['rate'])
            tenure = int(request.form['tenure'])
            tenure_type = request.form.get('tenure_type', 'years')
            
            # Convert to months if tenure is in years
            if tenure_type == 'years':
                tenure_months = tenure * 12
            else:
                tenure_months = tenure
            
            emi = calculate_emi(principal, rate, tenure_months)
            total_payment = emi * tenure_months
            total_interest = total_payment - principal
            
            # Generate amortization schedule
            schedule = []
            balance = principal
            monthly_rate = rate / 12 / 100
            
            for month in range(1, tenure_months + 1):
                interest = balance * monthly_rate
                principal_payment = emi - interest
                balance -= principal_payment
                
                if balance < 0:
                    balance = 0
                
                schedule.append({
                    'month': month,
                    'emi': emi,
                    'principal': principal_payment,
                    'interest': interest,
                    'balance': balance
                })
            
            result = f"""
            <div class="result">
                <h3>EMI Calculation Results</h3>
                
                <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; margin-bottom: 20px;">
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Monthly EMI</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">₹{emi:,.2f}</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Total Payment</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">₹{total_payment:,.2f}</div>
                    </div>
                    <div style="background: rgba(247, 37, 133, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--danger);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Total Interest</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--danger);">₹{total_interest:,.2f}</div>
                    </div>
                </div>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Payment Breakdown</h4>
                <div style="display: flex; justify-content: center; margin-bottom: 20px;">
                    <div style="width: 300px; height: 300px; position: relative;">
                        <canvas id="emiChart"></canvas>
                    </div>
                </div>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Amortization Schedule (First 12 Months)</h4>
                <div style="overflow-x: auto;">
                    <table class="info-table">
                        <tr>
                            <th>Month</th>
                            <th>EMI</th>
                            <th>Principal</th>
                            <th>Interest</th>
                            <th>Balance</th>
                        </tr>
                        {''.join(
                            f'<tr><td>{payment["month"]}</td><td>₹{payment["emi"]:,.2f}</td><td>₹{payment["principal"]:,.2f}</td><td>₹{payment["interest"]:,.2f}</td><td>₹{payment["balance"]:,.2f}</td></tr>'
                            for payment in schedule[:12])
                        }
                    </table>
                </div>
                
                <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                    <a href="javascript:void(0)" onclick="showFullSchedule()">Show full amortization schedule</a>
                </p>
                
                <div id="fullSchedule" style="display: none; margin-top: 20px;">
                    <h4 style="color: var(--primary);">Full Amortization Schedule</h4>
                    <div style="overflow-x: auto; max-height: 500px;">
                        <table class="info-table">
                            <tr>
                                <th>Month</th>
                                <th>EMI</th>
                                <th>Principal</th>
                                <th>Interest</th>
                                <th>Balance</th>
                            </tr>
                            {''.join(
                                f'<tr><td>{payment["month"]}</td><td>₹{payment["emi"]:,.2f}</td><td>₹{payment["principal"]:,.2f}</td><td>₹{payment["interest"]:,.2f}</td><td>₹{payment["balance"]:,.2f}</td></tr>'
                                for payment in schedule)
                            }
                        </table>
                    </div>
                </div>
                
                <script src="https://cdn.jsdelivr.net/npm/chart.js"></script>
                <script>
                    function showFullSchedule() {{
                        document.getElementById('fullSchedule').style.display = 'block';
                        document.querySelector('a[onclick="showFullSchedule()"]').style.display = 'none';
                    }}
                    
                    const ctx = document.getElementById('emiChart').getContext('2d');
                    new Chart(ctx, {{
                        type: 'doughnut',
                        data: {{
                            labels: ['Principal', 'Interest'],
                            datasets: [{{
                                data: [{principal}, {total_interest}],
                                backgroundColor: ['#4361ee', '#f72585'],
                                borderWidth: 1
                            }}]
                        }},
                        options: {{
                            responsive: true,
                            plugins: {{
                                legend: {{
                                    position: 'bottom',
                                }},
                                tooltip: {{
                                    callbacks: {{
                                        label: function(context) {{
                                            const label = context.label || '';
                                            const value = context.raw || 0;
                                            const total = context.dataset.data.reduce((a, b) => a + b, 0);
                                            const percentage = Math.round((value / total) * 100);
                                            return `${{label}}: ₹${{value.toLocaleString()}} (${{percentage}}%)`;
                                        }}
                                    }}
                                }}
                            }}
                        }}
                    }});
                </script>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check your inputs and try again.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="principal">Loan Amount (₹)</label>
            <input type="number" id="principal" name="principal" placeholder="e.g. 500000" min="1000" step="1000" required>
        </div>
        <div class="form-group">
            <label for="rate">Interest Rate (% per annum)</label>
            <input type="number" id="rate" name="rate" placeholder="e.g. 8.5" min="0.1" max="30" step="0.1" required>
        </div>
        <div class="form-group">
            <label for="tenure">Loan Tenure</label>
            <div style="display: flex; gap: 10px;">
                <input type="number" id="tenure" name="tenure" placeholder="e.g. 5" min="1" max="30" required style="flex: 1;">
                <select id="tenure_type" name="tenure_type" style="flex: 1;">
                    <option value="years">Years</option>
                    <option value="months">Months</option>
                </select>
            </div>
        </div>
        <button type="submit">Calculate EMI</button>
    </form>
    """
    
    return render_page(
        "EMI Calculator",
        form,
        result,
        description="Calculate Equated Monthly Installments for home, car, or personal loans"
    )

@app.route('/search-console', methods=['GET', 'POST'])
@log_tool_usage('search_console')
def search_console():
    result = ""
    if request.method == 'POST':
        domain = request.form['domain']
        try:
            # Simulate Search Console data with a delay
            time.sleep(2)
            
            # Simulated data - in a real app you'd use Google Search Console API
            simulated_data = {
                "total_clicks": 1245,
                "total_impressions": 56789,
                "average_ctr": 2.19,
                "average_position": 7.3,
                "top_pages": [
                    {"url": f"https://{domain}/blog/post1", "clicks": 345, "impressions": 12300, "ctr": 2.80, "position": 3.2},
                    {"url": f"https://{domain}/products", "clicks": 289, "impressions": 9800, "ctr": 2.95, "position": 4.1},
                    {"url": f"https://{domain}/about", "clicks": 156, "impressions": 6500, "ctr": 2.40, "position": 5.7},
                    {"url": f"https://{domain}/contact", "clicks": 98, "impressions": 4200, "ctr": 2.33, "position": 6.5},
                ],
                "top_queries": [
                    {"query": f"{domain} services", "clicks": 145, "impressions": 5600, "ctr": 2.59, "position": 3.8},
                    {"query": f"best {domain.split('.')[0]}", "clicks": 132, "impressions": 4900, "ctr": 2.69, "position": 4.2},
                    {"query": f"{domain.split('.')[0]} reviews", "clicks": 118, "impressions": 4500, "ctr": 2.62, "position": 4.5},
                    {"query": f"how to use {domain.split('.')[0]}", "clicks": 95, "impressions": 3800, "ctr": 2.50, "position": 5.1},
                ]
            }
            
            result = f"""
            <div class="result">
                <h3>Search Console Data for {domain}</h3>
                
                <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; margin-bottom: 20px;">
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Total Clicks</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{simulated_data['total_clicks']}</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Total Impressions</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{simulated_data['total_impressions']}</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Average CTR</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{simulated_data['average_ctr']}%</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Avg Position</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{simulated_data['average_position']}</div>
                    </div>
                </div>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Top Performing Pages</h4>
                <table class="info-table">
                    <tr>
                        <th>Page URL</th>
                        <th>Clicks</th>
                        <th>Impressions</th>
                        <th>CTR</th>
                        <th>Position</th>
                    </tr>
                    {''.join(
                        f'<tr><td><a href="{page["url"]}" target="_blank">{page["url"].split("/")[-1]}</a></td><td>{page["clicks"]}</td><td>{page["impressions"]}</td><td>{page["ctr"]}%</td><td>{page["position"]}</td></tr>'
                        for page in simulated_data['top_pages'])
                    }
                </table>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Top Search Queries</h4>
                <table class="info-table">
                    <tr>
                        <th>Query</th>
                        <th>Clicks</th>
                        <th>Impressions</th>
                        <th>CTR</th>
                        <th>Position</th>
                    </tr>
                    {''.join(
                        f'<tr><td>{query["query"]}</td><td>{query["clicks"]}</td><td>{query["impressions"]}</td><td>{query["ctr"]}%</td><td>{query["position"]}</td></tr>'
                        for query in simulated_data['top_queries'])
                    }
                </table>
                
                <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                    <h4 style="color: var(--success); margin-top: 0;">Optimization Recommendations</h4>
                    <ul style="margin-left: 20px;">
                        <li>Improve meta titles and descriptions for pages with high impressions but low CTR</li>
                        <li>Create content targeting queries with high impressions but low rankings</li>
                        <li>Enhance pages ranking between positions 4-10 to push them to the top 3</li>
                        <li>Analyze and improve internal linking to boost high-potential pages</li>
                    </ul>
                </div>
                
                <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                    Note: This is simulated data. In a real implementation, you would connect to the Google Search Console API.
                </p>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the domain name and try again.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="domain">Enter Domain Name (without http:// or https://)</label>
            <input type="text" id="domain" name="domain" placeholder="example.com" required>
        </div>
        <button type="submit">Get Search Console Data</button>
    </form>
    <p style="margin-top: 10px; color: var(--text-light); font-size: 0.9rem;">
        Note: This tool simulates Search Console data. To get real data, connect to the Google Search Console API.
    </p>
    """
    
    return render_page(
        "Search Console",
        form,
        result,
        description="View simulated search performance data (clicks, impressions, CTR)"
    )

@app.route('/keyword-analysis', methods=['GET', 'POST'])
@log_tool_usage('keyword_analysis')
def keyword_analysis():
    result = ""
    if request.method == 'POST':
        keyword = request.form['keyword']
        try:
            # Simulate keyword analysis with a delay
            time.sleep(2)
            
            # Simulated data - in a real app you'd use an API like SEMrush or Ahrefs
            simulated_data = {
                "search_volume": 5400,
                "keyword_difficulty": 68,
                "cpc": 2.45,
                "competition": "High",
                "trend": "rising",
                "related_keywords": [
                    {"keyword": f"{keyword} tips", "volume": 2400, "difficulty": 54},
                    {"keyword": f"best {keyword}", "volume": 3200, "difficulty": 72},
                    {"keyword": f"{keyword} guide", "volume": 1800, "difficulty": 61},
                    {"keyword": f"how to {keyword}", "volume": 2900, "difficulty": 65},
                    {"keyword": f"{keyword} tutorial", "volume": 1500, "difficulty": 58},
                ],
                "ranking_pages": [
                    {"url": f"https://example.com/{keyword.replace(' ', '-')}", "title": f"Ultimate Guide to {keyword.title()}", "da": 78},
                    {"url": f"https://blog.example.org/{keyword.replace(' ', '-')}", "title": f"10 Best {keyword.title()} Techniques", "da": 65},
                    {"url": f"https://www.example.net/{keyword.replace(' ', '-')}", "title": f"How to Master {keyword.title()}", "da": 72},
                ]
            }
            
            # Determine trend indicator
            trend_icon = "📈" if simulated_data['trend'] == "rising" else "📉" if simulated_data['trend'] == "falling" else "➡️"
            trend_color = "var(--success)" if simulated_data['trend'] == "rising" else "var(--danger)" if simulated_data['trend'] == "falling" else "var(--warning)"
            
            result = f"""
            <div class="result">
                <h3>Keyword Analysis for "{keyword}"</h3>
                
                <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; margin-bottom: 20px;">
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Search Volume</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">{simulated_data['search_volume']}/mo</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Keyword Difficulty</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: {"var(--danger)" if simulated_data['keyword_difficulty'] > 70 else "var(--warning)" if simulated_data['keyword_difficulty'] > 50 else "var(--success)"};">{simulated_data['keyword_difficulty']}/100</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">CPC</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: var(--primary);">${simulated_data['cpc']}</div>
                    </div>
                    <div style="background: rgba(67, 97, 238, 0.1); padding: 15px; border-radius: 8px; border-left: 4px solid var(--primary);">
                        <div style="font-size: 0.9rem; color: var(--text-light);">Competition</div>
                        <div style="font-size: 1.8rem; font-weight: bold; color: {"var(--danger)" if simulated_data['competition'] == "High" else "var(--warning)" if simulated_data['competition'] == "Medium" else "var(--success)"};">{simulated_data['competition']}</div>
                    </div>
                </div>
                
                <div style="margin-bottom: 20px; padding: 10px; background: rgba(67, 97, 238, 0.1); border-radius: 5px; text-align: center;">
                    <span style="font-size: 1.2rem; color: {trend_color};">Trend: {trend_icon} {simulated_data['trend'].title()}</span>
                </div>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Related Keywords</h4>
                <table class="info-table">
                    <tr>
                        <th>Keyword</th>
                        <th>Volume</th>
                        <th>Difficulty</th>
                    </tr>
                    {''.join(
                        f'<tr><td>{kw["keyword"]}</td><td>{kw["volume"]}</td><td>{kw["difficulty"]}</td></tr>'
                        for kw in simulated_data['related_keywords'])
                    }
                </table>
                
                <h4 style="margin-top: 20px; color: var(--primary);">Top Ranking Pages</h4>
                <table class="info-table">
                    <tr>
                        <th>Page</th>
                        <th>Title</th>
                        <th>Domain Authority</th>
                    </tr>
                    {''.join(
                        f'<tr><td><a href="{page["url"]}" target="_blank">{page["url"].split("/")[2]}</a></td><td>{page["title"]}</td><td>{page["da"]}</td></tr>'
                        for page in simulated_data['ranking_pages'])
                    }
                </table>
                
                <div style="margin-top: 20px; padding: 15px; background: rgba(76, 201, 240, 0.1); border-radius: 5px; border-left: 4px solid var(--success);">
                    <h4 style="color: var(--success); margin-top: 0;">Optimization Recommendations</h4>
                    <ul style="margin-left: 20px;">
                        <li>{"This keyword is highly competitive. Consider targeting long-tail variations instead." if simulated_data['keyword_difficulty'] > 70 else "This keyword has moderate competition. With good content, you can rank for it." if simulated_data['keyword_difficulty'] > 50 else "This keyword has low competition and could be a good target."}</li>
                        <li>Create comprehensive content targeting this keyword and its related terms</li>
                        <li>Analyze top ranking pages to identify content gaps you can fill</li>
                        <li>Build high-quality backlinks to pages targeting this keyword</li>
                        <li>{"Consider PPC campaigns since organic ranking may be difficult" if simulated_data['keyword_difficulty'] > 70 else ""}</li>
                    </ul>
                </div>
                
                <p style="margin-top: 15px; color: var(--text-light); font-size: 0.9rem;">
                    Note: This is simulated data. In a real implementation, you would use a keyword research API.
                </p>
            </div>
            """
        except Exception as e:
            result = f"""
            <div class="error">
                <i class="fas fa-exclamation-circle"></i> Error: {str(e)}
                <p style="margin-top: 10px;">Please check the keyword and try again.</p>
            </div>
            """
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="keyword">Enter Keyword to Analyze</label>
            <input type="text" id="keyword" name="keyword" placeholder="seo tools" required>
        </div>
        <button type="submit">Analyze Keyword</button>
    </form>
    <p style="margin-top: 10px; color: var(--text-light); font-size: 0.9rem;">
        Note: This tool simulates keyword research data. For real data, connect to an API like SEMrush or Ahrefs.
    </p>
    """
    
    return render_page(
        "Keyword Analysis",
        form,
        result,
        description="Get detailed analysis of any keyword including search volume, difficulty, and competition"
    )
@app.route('/scanner', methods=['GET', 'POST'])
def universal_scanner():
    result = ""
    if request.method == 'POST':
        scan_type = request.form['scan_type']
        data = request.form['data']
        
        if scan_type == "email":
            match = re.findall(r"[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-z]{2,}", data)
            result = f"<div class='result'><h3>Email Scan</h3><p>Found: {', '.join(match) if match else 'No valid email found'}</p></div>"
        
        elif scan_type == "website":
            match = re.findall(r"(https?://[^\s]+)", data)
            result = f"<div class='result'><h3>Website Scan</h3><p>Found: {', '.join(match) if match else 'No valid URL found'}</p></div>"
        
        elif scan_type == "phone":
            match = re.findall(r"\+?\d[\d\-\s]{8,}\d", data)
            result = f"<div class='result'><h3>Phone Scan</h3><p>Found: {', '.join(match) if match else 'No valid phone number found'}</p></div>"
        
        else:  # text
            word_count = len(data.split())
            result = f"<div class='result'><h3>Text Scan</h3><p>Word Count: {word_count}</p></div>"
    
    form = """
    <form method="POST">
        <div class="form-group">
            <label for="scan_type">Select Scan Type</label>
            <select id="scan_type" name="scan_type" required>
                <option value="email">Email</option>
                <option value="website">Website</option>
                <option value="phone">Phone</option>
                <option value="text">Text</option>
            </select>
        </div>
        <div class="form-group">
            <label for="data">Enter Data</label>
            <textarea id="data" name="data" required></textarea>
        </div>
        <button type="submit">Scan</button>
    </form>
    """
    return render_page("Universal Scanner", form, result, description="Scan for emails, websites, phone numbers, or analyze text")


# Advanced SEO routes
@app.route('/schema', methods=['GET', 'POST'])
@log_tool_usage('schema')
def schema_markup():
    result = ''
    if request.method == 'POST':
        url = request.form['url']
        try:
            if not url.startswith('http'):
                url = 'https://' + url
            res = requests.get(url, timeout=12)
            soup = BeautifulSoup(res.text, 'html.parser')
            scripts = soup.find_all('script', type='application/ld+json')
            found = []
            for s in scripts:
                try:
                    data = json.loads(s.string or '{}')
                    if isinstance(data, list):
                        found.extend(data)
                    else:
                        found.append(data)
                except Exception:
                    pass
            if found:
                rows = ''.join(
                    f"<tr><td>{i+1}</td><td>{item.get('@type','Unknown')}</td><td><pre style='white-space:pre-wrap'>{json.dumps(item, indent=2)[:2000]}</pre></td></tr>"
                    for i, item in enumerate(found[:10])
                )
                result = f"""
                <div class='result'>
                    <h3>Structured Data (JSON-LD) found on {url}</h3>
                    <table class='info-table'><tr><th>#</th><th>@type</th><th>JSON</th></tr>{rows}</table>
                </div>
                """
            else:
                result = "<div class='result'><h3>No JSON-LD structured data found.</h3></div>"
        except Exception as e:
            result = f"<div class='error'>Error: {str(e)}</div>"
    form = """
    <form method='POST'>
        <div class='form-group'>
            <label for='url'>Enter URL</label>
            <input type='url' id='url' name='url' placeholder='https://example.com' required>
        </div>
        <button type='submit'>Extract Schema</button>
    </form>
    """
    return render_page('Schema Markup', form, result, description='Extract JSON-LD structured data from a URL')


@app.route('/robots', methods=['GET', 'POST'])
@log_tool_usage('robots')
def robots_analyzer():
    result = ''
    if request.method == 'POST':
        site = request.form['site']
        try:
            site = site.rstrip('/')
            if not site.startswith('http'):
                site = 'https://' + site
            robots_url = site + '/robots.txt'
            res = requests.get(robots_url, timeout=10)
            text = res.text
            sitemaps = re.findall(r'^Sitemap:\s*(.*)$', text, re.MULTILINE | re.IGNORECASE)
            disallows = re.findall(r'^Disallow:\s*(.*)$', text, re.MULTILINE | re.IGNORECASE)
            allows = re.findall(r'^Allow:\s*(.*)$', text, re.MULTILINE | re.IGNORECASE)
            result = f"""
            <div class='result'>
                <h3>robots.txt for {site}</h3>
                <table class='info-table'>
                    <tr><th>Sitemaps</th><td>{'<br/>'.join(sitemaps) if sitemaps else 'None'}</td></tr>
                    <tr><th>Disallow</th><td>{'<br/>'.join(disallows) if disallows else 'None'}</td></tr>
                    <tr><th>Allow</th><td>{'<br/>'.join(allows) if allows else 'None'}</td></tr>
                </table>
                <h4 style='margin-top:20px;color:var(--primary)'>Raw File</h4>
                <pre style='background:var(--card-bg);padding:12px;border-radius:6px'>{text[:5000]}</pre>
            </div>
            """
        except Exception as e:
            result = f"<div class='error'>Error: {str(e)}</div>"
    form = """
    <form method='POST'>
        <div class='form-group'>
            <label for='site'>Enter Site (domain or URL)</label>
            <input type='text' id='site' name='site' placeholder='example.com' required>
        </div>
        <button type='submit'>Analyze robots.txt</button>
    </form>
    """
    return render_page('robots.txt Analyzer', form, result, description='Inspect robots.txt rules and sitemap entries')


@app.route('/sitemap', methods=['GET', 'POST'])
@log_tool_usage('sitemap')
def sitemap_analyzer():
    result = ''
    if request.method == 'POST':
        sitemap_url = request.form['sitemap_url']
        try:
            if not sitemap_url.startswith('http'):
                sitemap_url = 'https://' + sitemap_url
            res = requests.get(sitemap_url, timeout=12)
            urls = []
            try:
                root = ET.fromstring(res.text)
                ns = {'sm': 'http://www.sitemaps.org/schemas/sitemap/0.9'}
                for url in root.findall('.//sm:url', ns):
                    loc = url.find('sm:loc', ns)
                    lastmod = url.find('sm:lastmod', ns)
                    urls.append({'loc': loc.text if loc is not None else '', 'lastmod': (lastmod.text if lastmod is not None else '')})
            except ET.ParseError:
                pass
            if urls:
                rows = ''.join(
                    f"<tr><td><a href='{u['loc']}' target='_blank'>{u['loc']}</a></td><td>{u['lastmod']}</td></tr>"
                    for u in urls[:200]
                )
                result = f"""
                <div class='result'>
                    <h3>Sitemap URLs</h3>
                    <table class='info-table'><tr><th>URL</th><th>Last Modified</th></tr>{rows}</table>
                </div>
                """
            else:
                result = "<div class='result'><h3>No URLs found in sitemap (or not a standard sitemap).</h3></div>"
        except Exception as e:
            result = f"<div class='error'>Error: {str(e)}</div>"
    form = """
    <form method='POST'>
        <div class='form-group'>
            <label for='sitemap_url'>Sitemap URL</label>
            <input type='url' id='sitemap_url' name='sitemap_url' placeholder='https://example.com/sitemap.xml' required>
        </div>
        <button type='submit'>Parse Sitemap</button>
    </form>
    """
    return render_page('Sitemap Analyzer', form, result, description='Parse and list URLs from sitemap.xml')


@app.route('/broken-links', methods=['GET', 'POST'])
@log_tool_usage('broken_links')
def broken_links():
    result = ''
    if request.method == 'POST':
        url = request.form['url']
        try:
            if not url.startswith('http'):
                url = 'https://' + url
            res = requests.get(url, timeout=10)
            soup = BeautifulSoup(res.text, 'html.parser')
            links = [a['href'] for a in soup.find_all('a', href=True)]
            checked = []
            for href in links[:100]:
                try:
                    if href.startswith('/'):
                        base = f"{urlparse(url).scheme}://{urlparse(url).netloc}"
                        check_url = base + href
                    elif href.startswith('http'):
                        check_url = href
                    else:
                        continue
                    r = requests.head(check_url, timeout=6, allow_redirects=True)
                    status = r.status_code
                except Exception:
                    status = 'ERR'
                checked.append({'url': check_url, 'status': status})
            rows = ''.join(
                f"<tr><td><a href='{c['url']}' target='_blank'>{c['url']}</a></td><td>{c['status']}</td></tr>"
                for c in checked
            )
            result = f"""
            <div class='result'>
                <h3>Checked {len(checked)} links on {url}</h3>
                <table class='info-table'><tr><th>URL</th><th>Status</th></tr>{rows}</table>
            </div>
            """
        except Exception as e:
            result = f"<div class='error'>Error: {str(e)}</div>"
    form = """
    <form method='POST'>
        <div class='form-group'>
            <label for='url'>Enter URL</label>
            <input type='url' id='url' name='url' placeholder='https://example.com' required>
        </div>
        <button type='submit'>Find Broken Links</button>
    </form>
    """
    return render_page('Broken Links', form, result, description='Check page for broken links (up to 100)')


@app.route('/keyword-gap', methods=['GET', 'POST'])
@log_tool_usage('keyword_gap')
def keyword_gap():
    result = ''
    if request.method == 'POST':
        your_text = request.form.get('your_text', '')
        competitor_text = request.form.get('competitor_text', '')
        try:
            your_words = [w for w in word_tokenize(your_text.lower()) if w.isalpha()]
            comp_words = [w for w in word_tokenize(competitor_text.lower()) if w.isalpha()]
            sw = set(stopwords.words('english'))
            your_set = set([w for w in your_words if w not in sw])
            comp_set = set([w for w in comp_words if w not in sw])
            missing = list(comp_set - your_set)
            extra = list(your_set - comp_set)
            result = f"""
            <div class='result'>
                <h3>Keyword Gap Result</h3>
                <div style='display:grid;grid-template-columns:repeat(auto-fit, minmax(280px,1fr));gap:16px;'>
                    <div>
                        <h4 style='color:var(--primary)'>Missing (competitor has)</h4>
                        <div class='keyword-list'>{''.join(f"<span class='keyword-item'>{w}</span>" for w in missing[:100]) or 'None'}</div>
                    </div>
                    <div>
                        <h4 style='color:var(--primary)'>Unique To You</h4>
                        <div class='keyword-list'>{''.join(f"<span class='keyword-item'>{w}</span>" for w in extra[:100]) or 'None'}</div>
                    </div>
                </div>
            </div>
            """
        except Exception as e:
            result = f"<div class='error'>Error: {str(e)}</div>"
    form = """
    <form method='POST'>
        <div class='form-group'>
            <label for='your_text'>Your Page Text</label>
            <textarea id='your_text' name='your_text' placeholder='Paste your page text' required></textarea>
        </div>
        <div class='form-group'>
            <label for='competitor_text'>Competitor Page Text</label>
            <textarea id='competitor_text' name='competitor_text' placeholder='Paste competitor page text' required></textarea>
        </div>
        <button type='submit'>Compare</button>
    </form>
    """
    return render_page('Keyword Gap', form, result, description='Find terms competitor uses that you do not, and vice versa')


# Authentication routes
@app.route('/register', methods=['GET', 'POST'])
def register():
    if request.method == 'POST':
        name = request.form['name']
        email = request.form['email']
        password = request.form['password']
        password_hash = generate_password_hash(password)
        
        try:
            with sqlite3.connect(DB_PATH) as conn:
                cur = conn.cursor()
                cur.execute(
                    "INSERT INTO users (name, email, password_hash, created_at) VALUES (?, ?, ?, ?)",
                    (name, email, password_hash, datetime.utcnow().isoformat())
                )
                conn.commit()
            return redirect(url_for('login'))
        except sqlite3.IntegrityError:
            return render_page("Registration Failed", 
                "<div class='error'>Email already exists. Please try a different email.</div>")
    
    form = """
    <form method="POST" style="max-width: 400px; margin: 0 auto;">
        <div class="form-group">
            <label for="name">Full Name</label>
            <input type="text" id="name" name="name" required>
        </div>
        <div class="form-group">
            <label for="email">Email</label>
            <input type="email" id="email" name="email" required>
        </div>
        <div class="form-group">
            <label for="password">Password</label>
            <input type="password" id="password" name="password" required>
        </div>
        <button type="submit">Register</button>
        <p style="text-align: center; margin-top: 15px;">
            Already have an account? <a href="/login">Login here</a>
        </p>
    </form>
    """
    return render_page("Register", form)

@app.route('/login', methods=['GET', 'POST'])
def login():
    if request.method == 'POST':
        email = request.form['email']
        password = request.form['password']
        
        with sqlite3.connect(DB_PATH) as conn:
            conn.row_factory = sqlite3.Row
            cur = conn.cursor()
            cur.execute("SELECT * FROM users WHERE email = ?", (email,))
            user = cur.fetchone()
            
            if user and check_password_hash(user['password_hash'], password):
                session['user_id'] = user['id']
                session['user_name'] = user['name']
                session['is_admin'] = user['is_admin']
                
                next_url = request.args.get('next', url_for('home'))
                return redirect(next_url)
            else:
                return render_page("Login Failed", 
                    "<div class='error'>Invalid email or password. Please try again.</div>")
    
    form = """
    <form method="POST" style="max-width: 400px; margin: 0 auto;">
        <div class="form-group">
            <label for="email">Email</label>
            <input type="email" id="email" name="email" required>
        </div>
        <div class="form-group">
            <label for="password">Password</label>
            <input type="password" id="password" name="password" required>
        </div>
        <button type="submit">Login</button>
        <p style="text-align: center; margin-top: 15px;">
            Don't have an account? <a href="/register">Register here</a>
        </p>
    </form>
    """
    return render_page("Login", form)

@app.route('/logout')
def logout():
    session.clear()
    return redirect(url_for('home'))

@app.route('/profile')
@login_required
def profile():
    user_data = get_current_user()
    if not user_data:
        return redirect(url_for('login'))
    
    # Get usage statistics
    usage = get_user_usage_today(user_data['id'])
    
    # Get recent activity
    with sqlite3.connect(DB_PATH) as conn:
        conn.row_factory = sqlite3.Row
        cur = conn.cursor()
        cur.execute(
            "SELECT tool, created_at FROM search_logs WHERE user_id = ? ORDER BY created_at DESC LIMIT 10",
            (user_data['id'],)
        )
        recent_activity = cur.fetchall()
    
    # Parse allowed tools
    allowed_tools = user_data.get('allowed_tools', 'all')
    if allowed_tools == 'all':
        allowed_tools_list = "All Tools"
    elif allowed_tools == 'none':
        allowed_tools_list = "No Tools"
    else:
        try:
            tools_list = json.loads(allowed_tools)
            allowed_tools_list = ", ".join(tools_list) if tools_list else "No Tools"
        except (json.JSONDecodeError, TypeError):
            allowed_tools_list = "All Tools"
    
    # Format expiry date
    expiry_date = user_data.get('expiry_date')
    if expiry_date:
        try:
            expiry = datetime.fromisoformat(expiry_date)
            expiry_str = expiry.strftime('%Y-%m-%d')
            days_left = (expiry - datetime.now()).days
            if days_left < 0:
                expiry_status = f"<span style='color: var(--danger);'>Expired {abs(days_left)} days ago</span>"
            elif days_left < 7:
                expiry_status = f"<span style='color: var(--warning);'>Expires in {days_left} days</span>"
            else:
                expiry_status = f"<span style='color: var(--success);'>Expires in {days_left} days</span>"
        except ValueError:
            expiry_str = "N/A"
            expiry_status = ""
    else:
        expiry_str = "No Expiry"
        expiry_status = "<span style='color: var(--success);'>No Expiry</span>"
    
    activity_rows = ''.join([
        f"<tr><td>{activity['tool']}</td><td>{datetime.fromisoformat(activity['created_at']).strftime('%Y-%m-%d %H:%M')}</td></tr>"
        for activity in recent_activity
    ]) or "<tr><td colspan='2'>No recent activity</td></tr>"
    
    content = f"""
    <div style="max-width: 800px; margin: 0 auto;">
        <h2>User Profile</h2>
        
        <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(300px, 1fr)); gap: 20px; margin-bottom: 30px;">
            <div class="card">
                <h3 style="color: var(--primary); margin-top: 0;">Account Information</h3>
                <table class="info-table">
                    <tr><th>Name</th><td>{user_data['name']}</td></tr>
                    <tr><th>Email</th><td>{user_data['email']}</td></tr>
                    <tr><th>Account Status</th><td>
                        <span style="color: {'var(--success)' if user_data.get('status') == 'active' else 'var(--danger)'};">
                            {user_data.get('status', 'active').title()}
                        </span>
                    </td></tr>
                    <tr><th>Member Since</th><td>{datetime.fromisoformat(user_data['created_at']).strftime('%Y-%m-%d')}</td></tr>
                    <tr><th>Account Type</th><td>{'Administrator' if user_data.get('is_admin') else 'Regular User'}</td></tr>
                    <tr><th>Access Expiry</th><td>{expiry_str} {expiry_status}</td></tr>
                </table>
            </div>
            
            <div class="card">
                <h3 style="color: var(--primary); margin-top: 0;">Usage Statistics</h3>
                <table class="info-table">
                    <tr><th>Today</th><td>{usage['daily']}/{user_data.get('daily_limit', 50)}</td></tr>
                    <tr><th>This Week</th><td>{usage['weekly']}/{user_data.get('weekly_limit', 300)}</td></tr>
                    <tr><th>This Month</th><td>{usage['monthly']}/{user_data.get('monthly_limit', 1000)}</td></tr>
                </table>
                
                <div style="margin-top: 15px;">
                    <h4 style="color: var(--secondary); margin-bottom: 10px;">Usage Progress</h4>
                    
                    <div style="margin-bottom: 10px;">
                        <div style="display: flex; justify-content: space-between; margin-bottom: 5px;">
                            <span style="font-size: 0.9rem;">Daily ({usage['daily']}/{user_data.get('daily_limit', 50)})</span>
                            <span style="font-size: 0.9rem;">{min(100, round((usage['daily'] / user_data.get('daily_limit', 50)) * 100, 1))}%</span>
                        </div>
                        <div style="background: var(--input-bg); border-radius: 10px; overflow: hidden; height: 8px;">
                            <div style="height: 100%; background: var(--primary); width: {min(100, (usage['daily'] / user_data.get('daily_limit', 50)) * 100)}%;"></div>
                        </div>
                    </div>
                    
                    <div style="margin-bottom: 10px;">
                        <div style="display: flex; justify-content: space-between; margin-bottom: 5px;">
                            <span style="font-size: 0.9rem;">Weekly ({usage['weekly']}/{user_data.get('weekly_limit', 300)})</span>
                            <span style="font-size: 0.9rem;">{min(100, round((usage['weekly'] / user_data.get('weekly_limit', 300)) * 100, 1))}%</span>
                        </div>
                        <div style="background: var(--input-bg); border-radius: 10px; overflow: hidden; height: 8px;">
                            <div style="height: 100%; background: var(--secondary); width: {min(100, (usage['weekly'] / user_data.get('weekly_limit', 300)) * 100)}%;"></div>
                        </div>
                    </div>
                    
                    <div>
                        <div style="display: flex; justify-content: space-between; margin-bottom: 5px;">
                            <span style="font-size: 0.9rem;">Monthly ({usage['monthly']}/{user_data.get('monthly_limit', 1000)})</span>
                            <span style="font-size: 0.9rem;">{min(100, round((usage['monthly'] / user_data.get('monthly_limit', 1000)) * 100, 1))}%</span>
                        </div>
                        <div style="background: var(--input-bg); border-radius: 10px; overflow: hidden; height: 8px;">
                            <div style="height: 100%; background: var(--accent); width: {min(100, (usage['monthly'] / user_data.get('monthly_limit', 1000)) * 100)}%;"></div>
                        </div>
                    </div>
                </div>
            </div>
        </div>
        
        <div class="card">
            <h3 style="color: var(--primary); margin-top: 0;">Tool Access</h3>
            <p><strong>Allowed Tools:</strong> {allowed_tools_list}</p>
        </div>
        
        <div class="card">
            <h3 style="color: var(--primary); margin-top: 0;">Recent Activity</h3>
            <table class="info-table">
                <tr><th>Tool</th><th>Used At</th></tr>
                {activity_rows}
            </table>
        </div>
    </div>
    """
    
    return render_page("Profile", content)

@app.route('/admin')
@admin_required
def admin_dashboard():
    with sqlite3.connect(DB_PATH) as conn:
        conn.row_factory = sqlite3.Row
        cur = conn.cursor()
        
        # Get all users with their usage stats
        cur.execute("""
            SELECT u.*, 
                   COALESCE(usg.daily_count, 0) as today_usage,
                   COALESCE(usg.weekly_count, 0) as weekly_usage,
                   COALESCE(usg.monthly_count, 0) as monthly_usage
            FROM users u
            LEFT JOIN user_usage usg ON u.id = usg.user_id AND usg.date = ?
            ORDER BY u.created_at DESC
        """, (datetime.now().strftime('%Y-%m-%d'),))
        users = cur.fetchall()
        
        # Get overall statistics
        cur.execute("SELECT COUNT(*) FROM users")
        total_users = cur.fetchone()[0]
        
        cur.execute("SELECT COUNT(*) FROM users WHERE status = 'active'")
        active_users = cur.fetchone()[0]
        
        cur.execute("SELECT COUNT(*) FROM search_logs WHERE date(created_at) = date('now')")
        today_usage = cur.fetchone()[0]
    
    user_rows = []
    for user in users:
        # Parse allowed tools
        allowed_tools = user['allowed_tools']
        if allowed_tools == 'all':
            tools_display = "All Tools"
        elif allowed_tools == 'none':
            tools_display = "No Access"
        else:
            try:
                tools_list = json.loads(allowed_tools) if allowed_tools else []
                tools_display = f"{len(tools_list)} tools" if tools_list else "No Access"
            except (json.JSONDecodeError, TypeError):
                tools_display = "All Tools"
        
        # Format expiry
        expiry_date = user['expiry_date']
        if expiry_date:
            try:
                expiry = datetime.fromisoformat(expiry_date)
                days_left = (expiry - datetime.now()).days
                if days_left < 0:
                    expiry_display = f"<span style='color: var(--danger);'>Expired</span>"
                elif days_left < 7:
                    expiry_display = f"<span style='color: var(--warning);'>{days_left}d left</span>"
                else:
                    expiry_display = f"<span style='color: var(--success);'>{days_left}d left</span>"
            except ValueError:
                expiry_display = "N/A"
        else:
            expiry_display = "<span style='color: var(--success);'>No Expiry</span>"
        
        status_color = 'var(--success)' if user['status'] == 'active' else 'var(--danger)'
        
        user_rows.append(f"""
            <tr>
                <td>{user['name']}</td>
                <td>{user['email']}</td>
                <td><span style="color: {status_color};">{user['status'].title()}</span></td>
                <td>{tools_display}</td>
                <td>{user['today_usage']}/{user['daily_limit']}</td>
                <td>{expiry_display}</td>
                <td>
                    <a href="/admin/user/{user['id']}" class="btn" style="font-size: 0.8rem; padding: 5px 10px;">Edit</a>
                    <a href="/admin/user/{user['id']}/reset-usage" class="btn" style="font-size: 0.8rem; padding: 5px 10px; background: var(--warning);">Reset</a>
                </td>
            </tr>
        """)
    
    content = f"""
    <div style="max-width: 1200px; margin: 0 auto;">
        <h2>Admin Dashboard</h2>
        
        <div style="display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 20px; margin-bottom: 30px;">
            <div class="card" style="text-align: center;">
                <h3 style="color: var(--primary); margin: 0;">{total_users}</h3>
                <p style="margin: 5px 0;">Total Users</p>
            </div>
            <div class="card" style="text-align: center;">
                <h3 style="color: var(--success); margin: 0;">{active_users}</h3>
                <p style="margin: 5px 0;">Active Users</p>
            </div>
            <div class="card" style="text-align: center;">
                <h3 style="color: var(--secondary); margin: 0;">{today_usage}</h3>
                <p style="margin: 5px 0;">Tool Uses Today</p>
            </div>
        </div>
        
        <div class="card">
            <div style="display: flex; justify-content: space-between; align-items: center; margin-bottom: 20px;">
                <h3 style="color: var(--primary); margin: 0;">User Management</h3>
                <a href="/admin/user/new" class="btn">Add New User</a>
            </div>
            
            <table class="info-table">
                <tr>
                    <th>Name</th>
                    <th>Email</th>
                    <th>Status</th>
                    <th>Tools Access</th>
                    <th>Usage Today</th>
                    <th>Expiry</th>
                    <th>Actions</th>
                </tr>
                {''.join(user_rows)}
            </table>
        </div>
    </div>
    """
    
    return render_page("Admin Dashboard", content)

@app.route('/admin/user/new', methods=['GET', 'POST'])
@admin_required
def admin_add_user():
    if request.method == 'POST':
        name = request.form['name']
        email = request.form['email']
        password = request.form['password']
        status = request.form['status']
        allowed_tools = request.form.getlist('allowed_tools')
        daily_limit = int(request.form['daily_limit'])
        weekly_limit = int(request.form['weekly_limit'])
        monthly_limit = int(request.form['monthly_limit'])
        expiry_date = request.form['expiry_date'] or None
        
        password_hash = generate_password_hash(password)
        
        # Convert allowed_tools list to JSON
        if 'all' in allowed_tools:
            allowed_tools_json = 'all'
        elif not allowed_tools:
            allowed_tools_json = 'none'
        else:
            allowed_tools_json = json.dumps(allowed_tools)
        
        try:
            with sqlite3.connect(DB_PATH) as conn:
                cur = conn.cursor()
                cur.execute("""
                    INSERT INTO users (name, email, password_hash, status, allowed_tools, 
                                     daily_limit, weekly_limit, monthly_limit, expiry_date, created_at)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """, (name, email, password_hash, status, allowed_tools_json,
                      daily_limit, weekly_limit, monthly_limit, expiry_date,
                      datetime.utcnow().isoformat()))
                conn.commit()
            return redirect(url_for('admin_dashboard'))
        except sqlite3.IntegrityError:
            return render_page("Error", 
                "<div class='error'>Email already exists. Please try a different email.</div>")
    
    # Available tools for selection
    available_tools = [
        ('domain_age', 'Domain Age'),
        ('meta_tags', 'Meta Tags'),
        ('ssl_check', 'SSL Check'),
        ('status_code', 'Status Code'),
        ('backlinks', 'Backlinks'),
        ('page_speed', 'Page Speed'),
        ('social_preview', 'Social Preview'),
        ('keyword_density', 'Keyword Density'),
        ('grammar_check', 'Grammar Check'),
        ('age_calculator', 'Age Calculator'),
        ('emi_calculator', 'EMI Calculator'),
        ('search_console', 'Search Console'),
        ('universal_scanner', 'Universal Scanner'),
        ('schema_extractor', 'Schema Extractor'),
        ('robots_analyzer', 'Robots Analyzer'),
        ('sitemap_parser', 'Sitemap Parser'),
        ('broken_links', 'Broken Links'),
        ('keyword_gap', 'Keyword Gap'),
        ('keyword_analysis', 'Keyword Analysis'),
        ('rank_checker', 'Rank Checker'),
        ('seo_compare', 'SEO Compare'),
        ('qr_tools', 'QR Tools'),
    ]
    
    tools_checkboxes = ''.join([
        f'<label style="display: block; margin: 5px 0;"><input type="checkbox" name="allowed_tools" value="{key}"> {label}</label>'
        for key, label in available_tools
    ])
    
    form = f"""
    <form method="POST" style="max-width: 600px; margin: 0 auto;">
        <div class="form-group">
            <label for="name">Full Name</label>
            <input type="text" id="name" name="name" required>
        </div>
        <div class="form-group">
            <label for="email">Email</label>
            <input type="email" id="email" name="email" required>
        </div>
        <div class="form-group">
            <label for="password">Password</label>
            <input type="password" id="password" name="password" required>
        </div>
        <div class="form-group">
            <label for="status">Status</label>
            <select id="status" name="status" required>
                <option value="active">Active</option>
                <option value="inactive">Inactive</option>
            </select>
        </div>
        <div class="form-group">
            <label>Allowed Tools</label>
            <div style="max-height: 200px; overflow-y: auto; border: 1px solid var(--border); padding: 10px; border-radius: 5px;">
                <label style="display: block; margin: 5px 0;"><input type="checkbox" name="allowed_tools" value="all"> <strong>All Tools</strong></label>
                <hr style="margin: 10px 0;">
                {tools_checkboxes}
            </div>
        </div>
        <div style="display: grid; grid-template-columns: repeat(3, 1fr); gap: 10px;">
            <div class="form-group">
                <label for="daily_limit">Daily Limit</label>
                <input type="number" id="daily_limit" name="daily_limit" value="50" required>
            </div>
            <div class="form-group">
                <label for="weekly_limit">Weekly Limit</label>
                <input type="number" id="weekly_limit" name="weekly_limit" value="300" required>
            </div>
            <div class="form-group">
                <label for="monthly_limit">Monthly Limit</label>
                <input type="number" id="monthly_limit" name="monthly_limit" value="1000" required>
            </div>
        </div>
        <div class="form-group">
            <label for="expiry_date">Access Expiry Date (optional)</label>
            <input type="date" id="expiry_date" name="expiry_date">
        </div>
        <button type="submit">Create User</button>
        <a href="/admin" class="btn" style="background: var(--secondary); margin-left: 10px;">Cancel</a>
    </form>
    """
    
    return render_page("Add New User", form)

@app.route('/admin/user/<int:user_id>')
@admin_required  
def admin_edit_user(user_id):
    with sqlite3.connect(DB_PATH) as conn:
        conn.row_factory = sqlite3.Row
        cur = conn.cursor()
        cur.execute("SELECT * FROM users WHERE id = ?", (user_id,))
        user = cur.fetchone()
        
        if not user:
            return render_page("Error", "<div class='error'>User not found.</div>")
    
    # Parse allowed tools
    allowed_tools = user['allowed_tools']
    selected_tools = []
    if allowed_tools == 'all':
        selected_tools = ['all']
    elif allowed_tools != 'none':
        try:
            selected_tools = json.loads(allowed_tools) if allowed_tools else []
        except (json.JSONDecodeError, TypeError):
            selected_tools = []
    
    # Available tools for selection
    available_tools = [
        ('domain_age', 'Domain Age'),
        ('meta_tags', 'Meta Tags'),
        ('ssl_check', 'SSL Check'),
        ('status_code', 'Status Code'),
        ('backlinks', 'Backlinks'),
        ('page_speed', 'Page Speed'),
        ('social_preview', 'Social Preview'),
        ('keyword_density', 'Keyword Density'),
        ('grammar_check', 'Grammar Check'),
        ('age_calculator', 'Age Calculator'),
        ('emi_calculator', 'EMI Calculator'),
        ('search_console', 'Search Console'),
        ('universal_scanner', 'Universal Scanner'),
        ('schema_extractor', 'Schema Extractor'),
        ('robots_analyzer', 'Robots Analyzer'),
        ('sitemap_parser', 'Sitemap Parser'),
        ('broken_links', 'Broken Links'),
        ('keyword_gap', 'Keyword Gap'),
        ('keyword_analysis', 'Keyword Analysis'),
        ('rank_checker', 'Rank Checker'),
        ('seo_compare', 'SEO Compare'),
        ('qr_tools', 'QR Tools'),
    ]
    
    tools_checkboxes = ''.join([
        f'<label style="display: block; margin: 5px 0;"><input type="checkbox" name="allowed_tools" value="{key}" {"checked" if key in selected_tools else ""}> {label}</label>'
        for key, label in available_tools
    ])
    
    form = f"""
    <form method="POST" style="max-width: 600px; margin: 0 auto;">
        <div class="form-group">
            <label for="name">Full Name</label>
            <input type="text" id="name" name="name" value="{user['name']}" required>
        </div>
        <div class="form-group">
            <label for="email">Email</label>
            <input type="email" id="email" name="email" value="{user['email']}" required>
        </div>
        <div class="form-group">
            <label for="password">New Password (leave blank to keep current)</label>
            <input type="password" id="password" name="password">
        </div>
        <div class="form-group">
            <label for="status">Status</label>
            <select id="status" name="status" required>
                <option value="active" {"selected" if user['status'] == 'active' else ""}>Active</option>
                <option value="inactive" {"selected" if user['status'] == 'inactive' else ""}>Inactive</option>
            </select>
        </div>
        <div class="form-group">
            <label>Allowed Tools</label>
            <div style="max-height: 200px; overflow-y: auto; border: 1px solid var(--border); padding: 10px; border-radius: 5px;">
                <label style="display: block; margin: 5px 0;"><input type="checkbox" name="allowed_tools" value="all" {"checked" if 'all' in selected_tools else ""}> <strong>All Tools</strong></label>
                <hr style="margin: 10px 0;">
                {tools_checkboxes}
            </div>
        </div>
        <div style="display: grid; grid-template-columns: repeat(3, 1fr); gap: 10px;">
            <div class="form-group">
                <label for="daily_limit">Daily Limit</label>
                <input type="number" id="daily_limit" name="daily_limit" value="{user['daily_limit']}" required>
            </div>
            <div class="form-group">
                <label for="weekly_limit">Weekly Limit</label>
                <input type="number" id="weekly_limit" name="weekly_limit" value="{user['weekly_limit']}" required>
            </div>
            <div class="form-group">
                <label for="monthly_limit">Monthly Limit</label>
                <input type="number" id="monthly_limit" name="monthly_limit" value="{user['monthly_limit']}" required>
            </div>
        </div>
        <div class="form-group">
            <label for="expiry_date">Access Expiry Date (optional)</label>
            <input type="date" id="expiry_date" name="expiry_date" value="{user['expiry_date'] or ''}">
        </div>
        <button type="submit">Update User</button>
        <a href="/admin" class="btn" style="background: var(--secondary); margin-left: 10px;">Cancel</a>
        <a href="/admin/user/{user_id}/delete" class="btn" style="background: var(--danger); margin-left: 10px;" onclick="return confirm('Are you sure you want to delete this user?')">Delete User</a>
    </form>
    """
    
    return render_page(f"Edit User: {user['name']}", form)

@app.route('/admin/user/<int:user_id>', methods=['POST'])
@admin_required
def admin_update_user(user_id):
    name = request.form['name']
    email = request.form['email']
    password = request.form['password']
    status = request.form['status']
    allowed_tools = request.form.getlist('allowed_tools')
    daily_limit = int(request.form['daily_limit'])
    weekly_limit = int(request.form['weekly_limit'])
    monthly_limit = int(request.form['monthly_limit'])
    expiry_date = request.form['expiry_date'] or None
    
    # Convert allowed_tools list to JSON
    if 'all' in allowed_tools:
        allowed_tools_json = 'all'
    elif not allowed_tools:
        allowed_tools_json = 'none'
    else:
        allowed_tools_json = json.dumps(allowed_tools)
    
    try:
        with sqlite3.connect(DB_PATH) as conn:
            cur = conn.cursor()
            
            if password:
                password_hash = generate_password_hash(password)
                cur.execute("""
                    UPDATE users SET name = ?, email = ?, password_hash = ?, status = ?, 
                                    allowed_tools = ?, daily_limit = ?, weekly_limit = ?, 
                                    monthly_limit = ?, expiry_date = ?
                    WHERE id = ?
                """, (name, email, password_hash, status, allowed_tools_json,
                      daily_limit, weekly_limit, monthly_limit, expiry_date, user_id))
            else:
                cur.execute("""
                    UPDATE users SET name = ?, email = ?, status = ?, allowed_tools = ?, 
                                    daily_limit = ?, weekly_limit = ?, monthly_limit = ?, expiry_date = ?
                    WHERE id = ?
                """, (name, email, status, allowed_tools_json,
                      daily_limit, weekly_limit, monthly_limit, expiry_date, user_id))
            conn.commit()
        return redirect(url_for('admin_dashboard'))
    except sqlite3.IntegrityError:
        return render_page("Error", 
            "<div class='error'>Email already exists. Please try a different email.</div>")

@app.route('/admin/user/<int:user_id>/delete')
@admin_required
def admin_delete_user(user_id):
    with sqlite3.connect(DB_PATH) as conn:
        cur = conn.cursor()
        cur.execute("DELETE FROM users WHERE id = ? AND is_admin = 0", (user_id,))
        cur.execute("DELETE FROM search_logs WHERE user_id = ?", (user_id,))
        cur.execute("DELETE FROM user_usage WHERE user_id = ?", (user_id,))
        conn.commit()
    return redirect(url_for('admin_dashboard'))

@app.route('/admin/user/<int:user_id>/reset-usage')
@admin_required
def admin_reset_usage(user_id):
    with sqlite3.connect(DB_PATH) as conn:
        cur = conn.cursor()
        cur.execute("DELETE FROM user_usage WHERE user_id = ?", (user_id,))
        conn.commit()
    return redirect(url_for('admin_dashboard'))


if __name__ == '__main__':
    app.run(debug=True)