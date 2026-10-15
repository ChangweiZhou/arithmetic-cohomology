module

public import RequestProject.Faltings.Calculus.IntroRoadmap_Inputs

/-!
# Faltings "Calculus on Arithmetic Surfaces" — §1 claims (a) Riemann–Roch, (b) Hodge index

Precise `Prop` statements of the paper's claims (a) and (b) (§1, p. 387),
over the named inputs of `IntroRoadmap_Inputs.lean`.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable (X : ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)

/-- §1(a), Theorem 3 (§4): arithmetic Riemann–Roch.
`χ(L) = ½(L, L − ω_X) + χ(O_X)`, where `χ` is the volume Euler
characteristic `volH0 − volH1`. -/
public def ClaimRiemannRoch (cv : CohomVolumeData X Div S) : Prop :=
  ∀ L : Div, cv.volH0 L - cv.volH1 L
    = (1/2) * S.pair L (L - S.omega) + (cv.volH0 0 - cv.volH1 0)

/-- §1(a)(i): comparison inequality between the three volumes — ours
(axiomatic), Quillen's (analytic torsion), Arakelov's (geometric).
"Fortunately, we can prove an inequality between these different volumes,
and thus derive geometric consequences from our results." -/
public def ClaimVolumeComparison (cv : CohomVolumeData X Div S)
    (vd : VolumeData X Div) : Prop :=
  ∃ C : ℝ, ∀ L : Div,
    vd.volQuillen L ≤ C + cv.volH0 L ∧ cv.volH0 L ≤ C + vd.volArakelov L

/-- §1(a)(ii): "We can only deal, so to speak, with the difference between
H⁰ and H¹. As, for sufficiently high degree, the second term vanishes,
this is not so bad." -/
public def ClaimH1Vanishing (cv : CohomVolumeData X Div S) : Prop :=
  ∀ L : Div, S.deg L > cv.vanishBound → cv.volH1 L = 0

/-- §1(b), Theorem 4(a) (§5): for `v ∈ S_f`, `( , )` is negative
semi-definite on `V_v`, and the multiples of `F_v` are the only divisors
with square 0 in `V_v`. -/
public def ClaimHodgeA (fd : FibreData X Div) : Prop :=
  ∀ v, (∀ D ∈ fd.V v, S.pair D D ≤ 0) ∧
    (∀ D ∈ fd.V v, S.pair D D = 0 → ∃ r : ℝ, D = r • fd.fibre v)

/-- §1(b), Theorem 4(b): `( , )` is negative semi-definite on
`V = ⊕_v V_v`. -/
public def ClaimHodgeB (fd : FibreData X Div) : Prop :=
  ∀ D : Div, D ∈ (⨆ v, fd.V v : Submodule ℝ Div) → S.pair D D ≤ 0

/-- §1(b), Theorem 4(c): if `D` is perpendicular to each `V_v`
(in particular `deg D = 0`), then `(D,D) = −2[K:ℚ]·ĥ(D)`. -/
public def ClaimHodgeC (fd : FibreData X Div) : Prop :=
  ∀ D : Div, (∀ v (C : Div), C ∈ fd.V v → S.pair D C = 0) →
    S.pair D D = -2 * (X.fieldDegree : ℝ) * fd.ntHeight D

/-- §1(b), Theorem 4(d): the signature has one plus sign; the number of
minus signs is `Σ_v (#components(F_v) − 1) + rank Jac(X)(K) + 1`. -/
public def ClaimHodgeSignature (fd : FibreData X Div) : Prop := by
  haveI := fd.fintype
  exact ∃ P M : Submodule ℝ Div,
    (∀ x ∈ P, x ≠ 0 → 0 < S.pair x x) ∧
    (∀ x ∈ M, x ≠ 0 → S.pair x x < 0) ∧
    (∀ x ∈ P, ∀ y ∈ M, S.pair x y = 0) ∧
    Module.finrank ℝ P = 1 ∧
    Module.finrank ℝ M
      = (∑ v, (fd.ncomp v - 1)) + fd.jacRank + 1

/-- §1(b), Theorem 4(e): `( , )` is negative semi-definite on the divisors
perpendicular to any fibre `F_v`. -/
public def ClaimHodgeE (fd : FibreData X Div) : Prop :=
  ∀ D : Div, (∀ v, S.pair D (fd.fibre v) = 0) → S.pair D D ≤ 0

end ArithCoh.Faltings.Calculus.Formal
