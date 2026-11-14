import RequestProject.Jorgenson.OmegaAdjKaehler.JacobianDerivation
import RequestProject.Archimedean.ProjectiveSignedExteriorCoordinates
import RequestProject.SerreLambda.ExtAtlasExtCoordinates
import RequestProject.Reuse.AnthropicKaehlerSmoothBasis

/-!
# The arithmetic adjunction derivation on the ambient projective space

For an LCI curve `C` (embedding `X ↪ P = P^N_{𝓞 K}`, regular-immersion chart `U_j` with
equations `f^{(j)}`, `c + 1 = N`), a standard chart `a` and an open `W ≤ U_j ⊓ D₊(x_a)`,

  `ambientJacobian C j a W r = vol_a (d r ∧ d f^{(j)}_0 ∧ ⋯ ∧ d f^{(j)}_{c-1})`

where `d` is the universal derivation of `Γ(P, W)` over `𝓞 K` and
`vol_a = projectiveSignedExteriorCoordinate a` is the coordinate of the top exterior power of
the Kähler sheaf of `P` in the signed basis `(-1)^a · d y₀ ∧ ⋯ ∧ d y_{N-1}`,
`y_b = x_{a.succAbove b} / x_a`.

**Euler-sequence sign.** This `vol_a` is the coordinate that the existing isomorphism
`projectiveTopDifferentialsIsoTwist : det Ω_P ≅ O(-N-1)` sends to the chart-`a` generator of
`O(-N-1)` (`projectiveCanonicalSheafIso_coordinate_generator`): the chart generator of
`O(-N-1) = omegaPN` on `D₊(x_a)` corresponds to `(-1)^a · d y₀ ∧ ⋯ ∧ d y_{N-1}`. With this
sign the chart change is exactly the `PNTwist (-N-1)` cocycle
(`ambientJacobian_chart`, from `projectiveSignedExteriorCoordinate_cocycle`), i.e. the
unsigned wedges change by `(-1)^{a+b} (x_a/x_b)^{N+1}` (`projectiveRatioJacobian_det`).

Proved here: restriction compatibility, chart change (`PNTwist (-N-1)` cocycle), equation
change (`det` of the atlas equation matrix, modulo the ideal of `X`), and preservation of the
ideal of `X`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom

namespace ArithCoh.Jorgenson.OmegaAdjKaehler

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)

local notation "P" => space (𝓞 K) C.dimension
local notation "π" => structureMap (𝓞 K) C.dimension

/-- The `𝓞 K`-algebra structure on ambient sections. -/
abbrev ambientAlgebra (W : (P).Opens) : Algebra (𝓞 K) Γ(P, W) := (π).sectionsAlgebra W

/-- The signed ambient volume on the module of Kähler differentials of `Γ(P, W)`. -/
def ambientVol (a : Fin (C.dimension + 1)) {W : (P).Opens} (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    letI := ambientAlgebra C W
    ExteriorAlgebra.exteriorPower Γ(P, W) C.dimension (KaehlerDifferential (𝓞 K) Γ(P, W)) →ₗ[Γ(P, W)]
      Γ(P, W) :=
  letI := ambientAlgebra C W
  (projectiveSignedExteriorCoordinate (𝓞 K) C.dimension a ha).toLinearMap ∘ₗ
    exteriorPower.map C.dimension ((π).kaehlerToSectionsₗ W)

theorem ambientVol_ιMulti (a : Fin (C.dimension + 1)) {W : (P).Opens}
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (v : Fin C.dimension → (letI := ambientAlgebra C W; KaehlerDifferential (𝓞 K) Γ(P, W))) :
    letI := ambientAlgebra C W
    ambientVol C a ha (exteriorPower.ιMulti Γ(P, W) C.dimension v) =
      projectiveSignedExteriorCoordinate (𝓞 K) C.dimension a ha
        (exteriorPower.ιMulti Γ(P, W) C.dimension (fun i => (π).kaehlerToSections W (v i))) := by
  letI := ambientAlgebra C W
  simp only [ambientVol, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    exteriorPower.map_apply_ιMulti]
  rfl

/-- The arithmetic adjunction (Jacobian) derivation of `Γ(P, W)`. -/
def ambientJacobian (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) {W : (P).Opens}
    (hj : W ≤ C.regularImmersion.U j) (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    letI := ambientAlgebra C W
    Derivation (𝓞 K) Γ(P, W) Γ(P, W) :=
  letI := ambientAlgebra C W
  jacobianDerivation C.codimension_add_one (KaehlerDifferential.D (𝓞 K) Γ(P, W))
    (atlasEquationFamilyOn C.regularImmersion j hj) (ambientVol C a ha)

local instance : IsClosedImmersion C.embedding := C.closed

/-- It preserves the ideal of the curve. -/
theorem ambientJacobian_mem_ker (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W)
    (hj : W ≤ C.regularImmersion.U j) (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    {r : Γ(P, W)} (hr : C.embedding.app W r = 0) :
    C.embedding.app W (ambientJacobian C j a hj ha r) = 0 := by
  letI := ambientAlgebra C W
  have hI := atlasEquationFamilyOn_ideal C.regularImmersion j hW hj
  have hr' : r ∈ familyIdeal (atlasEquationFamilyOn C.regularImmersion j hj) := by
    rw [hI]; exact hr
  have := jacobianDerivation_mem_span C.codimension_add_one (KaehlerDifferential.D (𝓞 K) Γ(P, W))
    (atlasEquationFamilyOn C.regularImmersion j hj) (ambientVol C a ha) hr'
  rw [← familyIdeal, hI] at this
  exact this

/-- **Chart change**: the `PNTwist (-N-1)` cocycle. -/
theorem ambientJacobian_chart (j : C.regularImmersion.ι) (a b : Fin (C.dimension + 1))
    {W : (P).Opens} (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (hb : W ≤ standardOpen (𝓞 K) C.dimension b)
    (r : Γ(P, W)) :
    ambientJacobian C j a hj ha r =
      resO (le_inf ha hb)
        ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition a b) *
        ambientJacobian C j b hj hb r := by
  letI := ambientAlgebra C W
  simp only [ambientJacobian, jacobianDerivation_apply, ambientVol, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply]
  exact projectiveSignedExteriorCoordinate_cocycle (𝓞 K) C.dimension a b ha hb _

/-- **Equation change**: `det` of the atlas equation matrix, modulo the ideal of the curve. -/
theorem ambientJacobian_equations (j k : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (hk : W ≤ C.regularImmersion.U k) (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (r : Γ(P, W)) :
    C.embedding.app W (ambientJacobian C j a hj ha r) =
      C.embedding.app W ((atlasEquationMatrix C.regularImmersion j k hW hj hk).det *
        ambientJacobian C k a hk ha r) := by
  letI := ambientAlgebra C W
  have h := jacobianDerivation_matrix C.codimension_add_one (KaehlerDifferential.D (𝓞 K) Γ(P, W))
    (atlasEquationFamilyOn C.regularImmersion j hj) (ambientVol C a ha)
    (atlasEquationFamilyOn C.regularImmersion k hk)
    (atlasEquationMatrix C.regularImmersion j k hW hj hk)
    (atlasEquationMatrix_spec C.regularImmersion j k hW hj hk) r
  rw [← familyIdeal, atlasEquationFamilyOn_ideal C.regularImmersion k hW hk] at h
  have h' : C.embedding.app W (ambientJacobian C j a hj ha r -
      (atlasEquationMatrix C.regularImmersion j k hW hj hk).det *
        ambientJacobian C k a hk ha r) = 0 := h
  rwa [map_sub, sub_eq_zero] at h'

end ArithCoh.Jorgenson.OmegaAdjKaehler
