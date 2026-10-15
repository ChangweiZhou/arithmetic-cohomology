# Reproduce the new exact checks

Python 3 with SymPy:

```
python check_elliptic_sections.py
python check_remaining_branches.py
```

The second program uses the prior HSS scalar/Mobius input retained in `inputs`.
It does not fetch or modify a repository, run Lean, or evaluate a complete
Arakelov score. See RESEARCH_NOTE.md for geometric dependencies and open gaps.
