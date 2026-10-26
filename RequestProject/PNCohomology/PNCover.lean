module

public import RequestProject.PNCohomology.AffineAcyclic
public import RequestProject.PNCohomology.CechResolution
public import RequestProject.PNCohomology.CanonicalAdapter
public import RequestProject.SheafCohomology.P1SheafCohomology
public import RequestProject.PNCohomology.PNCoverTwistComparisonCore
public import RequestProject.PNCohomology.StandardAffineIntersectionsCore
public import RequestProject.PNCohomology.StandardCechCoverCore

/-!
# Iteration 3 (V–VII on `ℙᴺ`): the standard cover, acyclicity of `O(n)`, and the comparison

For `I : Finset (Fin (N+1))` put `X_I = ∏_{i ∈ I} X_i` and `D₊(X_I) = ⋂_{i ∈ I} D₊(X_i)`.

* **(A2)** `stdInter_eq_basicOpen`: `⋂_{i ∈ I} D₊(X_i) = D₊(X_I)` for every finite `I`;
  `Xprod_mem`: `X_I` is homogeneous of degree `|I|`; `isAffineOpen_stdInter`: for `I ≠ ∅` the
  intersection is affine.
* **(A3)** `PNTwist_Hq_stdInter_subsingleton`: `H^q(D₊(X_I), O(n)) = 0` for `q > 0`, `I ≠ ∅`
  (Mathlib `Sheaf.H'`), from the all-degree affine vanishing theorem (A1) and the actual frame of
  `PNTwist` on `D₊(X_i)`, `i ∈ I`.
* `pnSys`: the standard Čech system `I ↦ D₊(X_I)` (with `D₊(X_∅) = ℙᴺ`).
* **(C2) on `ℙᴺ`**: `pn_cechClass_surjective`, `pn_cechClass_eq_zero_iff`: the standard-cover
  Čech cohomology of the actual sheaf `O(n)` computes `H^{m+1}(ℙᴺ_R, O(n))`, for every `m`.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves ArithCoh.AffineAcyclic ArithCoh.CechRes

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### (A2) Finite intersections of standard opens -/

variable (R N) in
variable (R N) in
/-! ### (A3) Acyclicity of `O(n)` on the standard intersections -/

/-! ### The standard Čech system -/

variable (R N) in
end ArithCoh.PNCoh
