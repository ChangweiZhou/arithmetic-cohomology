/-!
# Project starter module

The project library is built through the explicit `RequestProject.+` Lake glob.
This starter module declares no mathematics and is not imported by the project
sources. The unused umbrella `import Mathlib`, scoped opens, and file-local
pretty-printing/resource options were removed so checking this empty module
does not load every Mathlib artifact. Mathematical modules keep their own
explicit imports and proof settings.
-/
