"""Check the pinned production library and license, ignoring upstream scripts."""
from hashlib import sha256
from pathlib import Path
import json
base = Path(__file__).resolve().parent
src = base / "upstream"
receipt_bytes = (src / "VERIFICATION_RECEIPT.json").read_bytes()
if sha256(receipt_bytes).hexdigest() != "165509099dbb7f5907fc0ef603025f0cc3c95464db9af6ad1f9b7414d9569bc9":
    raise ValueError("Verification receipt does not match the pinned revision")
receipt = json.loads(receipt_bytes)
files = [name for name in receipt["files"] if (name.endswith(".lean") and name != "Challenge.lean") or name == "LICENSE"]
if len(files) != 37: raise ValueError("Expected 37 upstream sources including LICENSE")
for name in files:
    if Path(name).name != name: raise ValueError(name)
    data = (src / name).read_bytes()
    if sha256(data).hexdigest() != receipt["files"][name]["sha256"]:
        raise ValueError(f"Source digest mismatch: {name}")
print(f"Checked {len(files)} upstream files against the pinned release receipt.")
