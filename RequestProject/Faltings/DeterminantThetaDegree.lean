import RequestProject.Faltings.ThetaHeight

/-!
# Faltings 1984, §5: the determinant–theta degree comparison (Theorem 4c input)

The remaining geometric input for the Hodge height identity
(`hodge_height_identity_of_rr_theta`): the degree of the determinant
line bundle identified with `𝒪(−Θ)` along the ray `E + n•d`.

The comparison is factored into its three standard links
(Faltings 1984, §5, pp. 408–409):

1. `detDeg_eq_chi`: `deg λ(RΓ(X, 𝒪(x)))) = χ(X, 𝒪(x))` — the
   determinant-line formalism: the (Arakelov) degree of a determinant
   of cohomology is the alternating sum of the ranks.
2. `det_baseChange`: `detDeg (E + n•d) = univDetDeg n` — cohomology and
   base change: the determinant of the fibre over `E + n•d` is the
   pullback of the universal determinant line `λ(RΓ(X, 𝒴))` on
   `P ⊂ Pic^{g-1}`.
3. `theta_identification`: `univDetDeg n = metricConstant − [K:ℚ]·h_Θ(n•x)`
   — the degree form of `λ(RΓ(X, 𝒴)) ≅ 𝒪_P(−Θ)` (see-saw principle),
   with `h_Θ` the Weil height for the theta divisor.

Links 1–2 belong to the determinant-line formalism (the actual `det RΓ`
construction is the determinant lane's territory); link 3 is the deep
theta-divisor geometry.  Each is a standard, precisely-stated fact;
none is proved here — they are the exact named hypotheses.

**Proved here**: the assembly `thetaDegree`
(`χ(E + n•d) = c − [K:ℚ]·θ(n)`, the `hThetaDegree` input of
`hodge_height_identity_of_rr_theta`) and its `NeronTateInput.bundleId`
shape (the Calculus-level Theorem 4c input `hodge4c`).

The full `ThetaHeightData` assembly (adding Tate's height machine) is in
`DeterminantThetaHeight.lean`.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- The determinant–theta degree comparison data (Faltings 1984 §5).

`detDeg x` is the Arakelov degree of the determinant line bundle
`λ(RΓ(X, 𝒪(x)))`; `univDetDeg n` is the degree of the universal
determinant line `λ(RΓ(X, 𝒴))` pulled back along the section
`E + n•d` of `P ⊂ Pic^{g-1}`. -/
structure DetThetaDegreeData (chi : D → ℝ) (degreeK : ℝ) (E d : D) where
  thetaHeight : ℕ → ℝ
  metricConstant : ℝ
  detDeg : D → ℝ
  univDetDeg : ℕ → ℝ
  /-- Link 1: the degree of the determinant line is the Euler characteristic. -/
  detDeg_eq_chi : ∀ x : D, detDeg x = chi x
  /-- Link 2: cohomology and base change for the universal family. -/
  det_baseChange : ∀ n : ℕ, detDeg (E + n • d) = univDetDeg n
  /-- Link 3: the degree form of `λ(RΓ(X,𝒴)) ≅ 𝒪_P(−Θ)` (see-saw). -/
  theta_identification : ∀ n : ℕ,
    univDetDeg n = metricConstant - degreeK * thetaHeight n

namespace DetThetaDegreeData

variable {chi : D → ℝ} {degreeK : ℝ} {E d : D}
  (C : DetThetaDegreeData chi degreeK E d)

/-- The assembled degree formula:
`χ(E + n•d) = metricConstant − [K:ℚ] · thetaHeight n`.

This is exactly the `hThetaDegree` hypothesis consumed by
`hodge_height_identity_of_rr_theta`. -/
theorem thetaDegree (n : ℕ) :
    chi (E + n • d) = C.metricConstant - degreeK * C.thetaHeight n := by
  rw [← C.detDeg_eq_chi, C.det_baseChange, C.theta_identification]

/-- The `NeronTateInput.bundleId` shape (Calculus-level Theorem 4c,
`hodge4c`): with the metric constant absorbed into the left side, the
determinant degree is `−[K:ℚ]` times the theta height. -/
theorem bundleId_eq (n : ℕ) :
    chi (E + n • d) - C.metricConstant = -degreeK * C.thetaHeight n := by
  rw [C.thetaDegree n]
  ring

end DetThetaDegreeData

end ArithCoh.Faltings
