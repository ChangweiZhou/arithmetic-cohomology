# Reproduce

Run:

```sh
OPENBLAS_NUM_THREADS=1 python -B check_packet.py
```

Requires Python 3, NumPy and SymPy. No network, Sage, PARI or Lean is used.
The script regenerates `results.json` from the equations and module definitions.
The geometric proofs and their limits are in `RESEARCH_NOTE.md`.

The result is a new degree-64 geometric kernel packet, not a completed BMY
stress row, a certified new field discriminant, or a Lean-built curve.
