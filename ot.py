from playwright.sync_api import Playwright, sync_playwright, expect

# Constants for configuration
BASE_URL = "https://online.attitdc.in/"  # Replace this with the actual site
USERNAME = "techsupport"
PASSWORD = "ATt$pyJ%#2O26"
CUSTOMER_ID = "ATT08836"
SUPPLIER_ID = "SUP13356"
AIRLINE_CODE = "6E8"
FLIGHT_NUM = "123"
DEP_AIRPORT = "delhi"
ARR_AIRPORT = "bom"
DEP_TIME = "1100"
ARR_TIME = "1200"
BOOKING_CLASS = "E"
SECTOR_DURATION = "60"
PASSENGER_FIRST_NAME = "Test"
PASSENGER_LAST_NAME = "testname"
SEAT = "2s"
BAGGAGE = "10kg"
BASIC_FARE = "10"
K3 = "5"
TAX = "10"
SSR = "1"

def run(playwright: Playwright) -> None:
    browser = playwright.chromium.launch(headless=False)
    context = browser.new_context()
    page = context.new_page()

    # Visit site
    page.goto(BASE_URL)

    # Login
    page.get_by_role("textbox", name="UserName:").fill(USERNAME)
    page.get_by_role("textbox", name="Password").fill(PASSWORD)
    page.get_by_text("Login with New OTP").click()

    # Close notification
    try:
        page.locator("#closenotify").click(timeout=3000)
    except:
        print("No notification popup to close")

    # Navigate to Admin Panel > Domestic Booking
    page.get_by_role("link", name="Profile").click()
    page.get_by_text("Admin Panel").click()

    # Close overlay if present
    try:
        page.locator(".jqmOverlay").click(timeout=3000)
    except:
        pass

    page.get_by_role("link", name="Domesting Booking New").click()

    try:
        page.locator(".jqmOverlay").click(timeout=3000)
    except:
        pass

    # Fill flight booking details
    page.locator("#triptype").select_option("OneWay")
    page.get_by_label("Cabin Class*").select_option("Y")

    # Fill Customer ID
    cust_box = page.get_by_role("textbox", name="CustomerID *")
    cust_box.fill(CUSTOMER_ID)
    page.get_by_text("Attadmin ( ATT08836 ) - New").click()

    # Agent actions
    page.get_by_role("button", name="Fill Agent Contact Details").click()
    page.get_by_role("button", name="Get Balance").click()

    # Supplier & flight details
    page.get_by_label("SupplierId *").select_option(SUPPLIER_ID)
    page.locator("#oscar0").select_option(AIRLINE_CODE)
    page.locator("#osflightnum0").fill(FLIGHT_NUM)
    
    # Departure and Arrival Airports
    page.locator("#osdepairport0").fill(DEP_AIRPORT)
    page.get_by_text("Delhi", exact=True).click()

    page.locator("#osarrairport0").fill(ARR_AIRPORT)
    page.get_by_text("BOM(Chhatrapati Shivaji)").click()

    # Dates
    page.locator("#osflightdate0").click()
    page.get_by_role("link", name="6", exact=True).first.click()

    page.locator("#arrflightdate0").click()
    page.get_by_role("link", name="6", exact=True).first.click()

    # Times and classes
    page.locator("#osdeptime0").fill(DEP_TIME)
    page.locator("#osarrtime0").fill(ARR_TIME)
    page.locator("#osbookingclass0").fill(BOOKING_CLASS)
    page.locator("#ossectordur0").fill(SECTOR_DURATION)

    # Passenger details
    page.locator("#adtsalutation0").select_option("Mr")
    page.locator("#adtfirstname0").fill(PASSENGER_FIRST_NAME)
    page.locator("#adtlastname0").fill(PASSENGER_LAST_NAME)
    page.get_by_role("textbox", name="Seat").fill(SEAT)
    page.get_by_role("textbox", name="Baggage").fill(BAGGAGE)

    # Fare components
    page.locator("#adtbasiconward").fill(BASIC_FARE)
    page.locator("#adtk3onward").fill(K3)
    page.locator("#adttaxonward").fill(TAX)
    page.locator("#adtssronward").fill(SSR)

    # Commission and submission
    page.get_by_role("button", name="update").click()
    page.get_by_role("button", name="Auto Fill Agent Commissions").click()
    #page.get_by_role("button", name="Next").click()

    # Dismiss pop-up dialog if it appears
   # page.once("dialog", lambda dialog: dialog.dismiss())
    #page.get_by_role("button", name="Proceed").click()

    # Close context/browser
    #context.close()
    #browser.close()


# Run the script
with sync_playwright() as playwright:
    run(playwright)
