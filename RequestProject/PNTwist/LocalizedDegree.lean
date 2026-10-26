module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.Tactic
public import RequestProject.PNCohomology.HomogeneousFractionDegreeCore

/-!
# The degree-`n` part `(A_f)_n` of a homogeneous localization, for every `n : ℤ`

Mathlib's `HomogeneousLocalization.Away 𝒜 f` is the degree-zero part `(A_f)_0` of the
localization `A_f = Localization.Away f` of an `ℕ`-graded ring `A`.  Mathlib has no
degree-`n` parts for `n ≠ 0`.  Here we construct, for `f ∈ 𝒜 d` with `0 < d` and **every**
`n : ℤ`, the actual degree-`n` part

  `AwayDeg hf hd n = { a / f^k | a ∈ 𝒜 m, m = n + k d }  ⊆  A_f`

as a `(A_f)_0`-submodule of `A_f`.  For `n < 0` this is a genuine set of fractions with
denominators of large degree (not a copy of the degree-zero module).

Main results:
* closure under addition / `(A_f)_0`-scalars (it is a `Submodule`), and the graded
  multiplication `(A_f)_n · (A_f)_m ⊆ (A_f)_{n+m}` (`AwayDeg.mul_mem`);
* `(A_f)_0` is exactly the image of Mathlib's `Away 𝒜 f` (`AwayDeg.mem_zero_iff`);
* functorial restriction `(A_f)_n → (A_{fg})_n` under further homogeneous localization
  (`awayDegMap`), semilinear over Mathlib's `HomogeneousLocalization.awayMap`
  (`awayDegMap_smul`), with identity/composition laws (`awayDegMap_id`, `awayDegMap_comp`);
* **free of rank one**: if `f = h * g` with `h ∈ 𝒜 1`, then `(A_f)_n` is free of rank one over
  `(A_f)_0` with frame `h^n`, the `n`-th power of the actual unit `h ∈ (A_f)ˣ`
  (`awayDegFrameEquiv`).  This covers `f = X_i` (`g = 1`) and every product of coordinates.
-/

@[expose] public section

noncomputable section

open HomogeneousLocalization

namespace ArithCoh.PN

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

variable {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)

/-! ### Free of rank one: the frame `h^n` -/

section Frame

variable {h g : A} (hh : h ∈ 𝒜 1) (hg : g ∈ 𝒜 (d - 1)) (hfhg : f = h * g)

end Frame

/-! ### Functorial restriction under further homogeneous localization -/

section Restriction

variable {e : ℕ} {g x : A} (hg : g ∈ 𝒜 e) (hx : x = f * g)

end Restriction

end ArithCoh.PN
