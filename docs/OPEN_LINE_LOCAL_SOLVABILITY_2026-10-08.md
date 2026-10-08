# Local lifting on arbitrary actual analytic opens

The new actual-open local lifting producer and seven-query audit passed Lean 4.28.0; each closure is exactly `propext`, `Classical.choice`, `Quot.sound`. After assigning the file-local topology instance a unique name, both were checked again. The joint `ComplexFibreLineIntegrationAudit` also passed, loading the actual line branches together. No full repository build was run.

`complexFibreOpenLineDbar_locally_surjective` takes a locally rank-one coefficient sheaf L, an actual analytic open Ω, p∈Ω, and an actual smooth line-valued one-form α on Ω. It proves

    ∃ V ≤ Ω, p∈V ∧ ∃ β,
      complexFibreOpenLineDbar V β = restrict α to V.

Here V is the literal inverse-chart image of a positive ball, and β is an actual member of the checked smooth zero-section space on V. The proof extracts the given form's smooth scalar coefficient, applies the proved Cauchy local solver, then transports its potential into every frame by g_ji·u(T_ji). Smoothness follows from actual transition analyticity. The actual triple cocycle and coordinate composition prove descent. Differentiated covariance and the input form's genuine weighted pullback relation prove the stated equality of actual forms.

Thus local lifting is derived from the actual analytic construction; it is not a field assumed by a proposed sheaf resolution. Its categorical epimorphism consequence and the intrinsic holomorphic-kernel sheaf are the next packaging steps. This theorem does not assert surjectivity on global curve sections or vanishing of H¹. Fineness, acyclicity, algebraic-to-analytic cohomology comparison, Hodge and Quillen conclusions remain separate.
