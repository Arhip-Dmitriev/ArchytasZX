"""Runs decide, certificate and lean_export on one benchmark point; argv: equation n d out.lean (n or d may be '-'; a trailing ! uses the false-set record from fs/$FS)."""

import json
import os
import sys
import time
from pathlib import Path

sys.set_int_max_str_digits(0)
from benchmarks import breaks, stages, subject  # noqa: E402
import archytaszx  # noqa: E402

print("imports", Path(archytaszx.__file__).parent, Path(subject.__file__).parent, flush=True)

eq = sys.argv[1]
n = None if sys.argv[2] == "-" else int(sys.argv[2])
d = None if sys.argv[3] == "-" else int(sys.argv[3])
out = Path(sys.argv[4]).resolve()
insts = {i.id: i for i in subject.instances(list(subject.catalogue()))}
base = eq.rstrip("!")
inst = insts[base]
if eq.endswith("!"):
    fs = Path(__file__).resolve().parent / "fs" / os.environ.get("FS", "fs-b706b5b.json")
    recs = {r["equation"]: r for r in json.loads(fs.read_text())["records"]}
    inst = breaks.false_instance(recs[base], {base: inst})
sc = subject.script(inst, n, d)
run_ = stages.new_run()
keys = ("status", "verdict", "certified", "lean_semantics", "lean_bytes", "kernel", "detail", "certificate_kind")
for name, f in (
    ("decide", lambda: stages.decide_stage(run_, sc.text)),
    ("certificate", lambda: stages.certificate_stage(run_)),
    ("lean_export", lambda: stages.lean_export_stage(run_, out)),
):
    t = time.time()
    r = f()
    print(name, f"{time.time() - t:.1f}s", {k: v for k, v in r.items() if k in keys}, flush=True)
