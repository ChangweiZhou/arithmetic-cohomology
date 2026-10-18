# Reproduce the double-squeeze iteration

Python 3 with SymPy is required. From this directory run:

```sh
python check_richelot.py
python check_stress.py
```

They recreate `richelot_checks.json`, `stress_checks.json` and
`q2_checked_chart.json`. Both scripts fail on a failed exact assertion.
They neither use Lean nor execute network requests.

Read `RESEARCH_NOTE.md` for the geometric arguments and their stated external
inputs. `SOURCES.md` pins repository and publication provenance. `MANIFEST.json`
records the actual shipped bytes. Decimal values in result JSON are diagnostic;
the node contribution and score penalty are also given as exact logarithmic
expressions. No full BMY score or elliptic regulator height is claimed.
