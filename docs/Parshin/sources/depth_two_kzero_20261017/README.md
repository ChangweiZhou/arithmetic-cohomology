# k=0 test of the existing depth-two packet

Read `RESEARCH_NOTE.md` for the proofs, source boundaries and arithmetic limitations.

Run with Python, NumPy and SymPy:

```sh
python -B run_checks.py
```

The runner validates hashes, reproduces the original packet calculation, executes
the new exact lattice and theta computations in a temporary copy, and requires
four byte-identical certificate outputs. No network, Sage, PARI, Lean or external
interval library is needed. The theta certificate uses exact Python integers and
fractions; its infinite-tail proof is in the note.

New conclusions: the k=0 quotients of the 576 packet kernels split as 464
indecomposable, 72 elliptic-times-surface, and 40 triple-elliptic ppavs. The old
explicit K_* has a certified nonhyperelliptic Jacobian at k=0. The 464 good set
is not automatically a globally invariant subpacket: the actual monodromy remains
unidentified. No curve equation, stable-field discriminant or BMY score is claimed.
