"""Maintain the set of modules imported by the one-command check."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
modules = sorted(".".join(p.relative_to(root).with_suffix("").parts)
                 for p in (root / "Quasigroup").rglob("*.lean"))
filename = root / "Quasigroup.lean"
content = "".join(f"import {m}\n" for m in modules)
if "--check" in sys.argv:
    if not filename.is_file() or filename.read_text() != content:
        raise SystemExit("Quasigroup.lean is out of sync. Run python3 scripts/root.py")
else:
    filename.write_text(content)
print(f"Root imports {len(modules)} modules.")
