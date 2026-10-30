import FaltingsRRActualNativeComplexAdjunction

/-!
# The adjunction derivation on complex-fibre sections

`curveJacobian`: `ambientJacobian` descended to `Γ(X, X ∩ W)`; `fibreJacobian`: its base change
along the pushout `Γ(X_σ, ι⁻¹(X ∩ W)) = ℂ ⊗[𝓞 K] Γ(X, X ∩ W)`;
`exists_isAdjunctionDerivation`: its extension to every basic open of `ι⁻¹(X ∩ W)`;
`derivation_ext_fibre`: such derivations (into any module) are determined on pulled-back
ambient sections.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Curves

open ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates
namespace ArithCoh.Jorgenson.OmegaAdjKaehler

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "P" => space (𝓞 K) C.dimension
local notation "Xσ" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "ισ" => complexFibreι C.toProjectiveFlatRelativeCurve σ

local instance : IsClosedImmersion C.embedding := C.closed

local instance fibreComplexAlgebra (Z : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, Z) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Z

/-- `Γ(P, W)` acts on curve sections by the embedding. -/
abbrev curveSectionAlgebra (W : (P).Opens) : Algebra Γ(P, W) Γ(C.X, curveOpen C W) :=
  (C.embedding.app W).hom.toAlgebra

theorem curve_isScalarTower (W : (P).Opens) :
    letI := ambientAlgebra C W
    letI := affineScalarAlgebra C₀ (curveOpen C W)
    letI := curveSectionAlgebra C W
    IsScalarTower (𝓞 K) Γ(P, W) Γ(C.X, curveOpen C W) := by
  letI := ambientAlgebra C W
  letI := affineScalarAlgebra C₀ (curveOpen C W)
  letI := curveSectionAlgebra C W
  exact IsScalarTower.of_algebraMap_eq fun a => (embedding_app_algebraMap C W a).symm

/-- The adjunction derivation of curve sections `Γ(X, X ∩ W)`. -/
def curveJacobian (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) {W : (P).Opens}
    (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    letI := affineScalarAlgebra C₀ (curveOpen C W)
    Derivation (𝓞 K) Γ(C.X, curveOpen C W) Γ(C.X, curveOpen C W) :=
  letI := ambientAlgebra C W
  letI := affineScalarAlgebra C₀ (curveOpen C W)
  letI := curveSectionAlgebra C W
  haveI := curve_isScalarTower C W
  quotientDerivation (C.embedding.app_surjective W hW)
    ((Algebra.linearMap Γ(P, W) Γ(C.X, curveOpen C W)).compDer (ambientJacobian C j a hj ha))
    (fun r hr => ambientJacobian_mem_ker C j a hW hj ha hr)

theorem curveJacobian_apply (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (r : Γ(P, W)) :
    curveJacobian C j a hW hj ha (C.embedding.app W r) =
      C.embedding.app W (ambientJacobian C j a hj ha r) := by
  letI := ambientAlgebra C W
  letI := affineScalarAlgebra C₀ (curveOpen C W)
  letI := curveSectionAlgebra C W
  haveI := curve_isScalarTower C W
  exact quotientDerivation_algebraMap (C.embedding.app_surjective W hW) _ _ r


/-- All algebra structures on `B_W = Γ(X_σ, ι⁻¹(X ∩ W))`, bundled as a tactic-free preamble. -/
theorem fibre_isPushout (W : (P).Opens) (hW : IsAffineOpen W) :
    letI := fibreSectionAlgebra C₀ σ (curveOpen C W)
    letI := fibreArithAlgebra C₀ σ (curveOpen C W)
    letI : Algebra (𝓞 K) Γ(C.X, curveOpen C W) := affineScalarAlgebra C₀ (curveOpen C W)
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI := affineSectionAlgebra (complexFibreMap C₀ σ) (fibreOpen C σ W)
    haveI := complexFibreAffine_isScalarTower_arith C₀ σ (curveOpen C W)
    haveI := complexFibreAffine_isScalarTower_complex C₀ σ (curveOpen C W) (hW.preimage C.embedding)
    Algebra.IsPushout (𝓞 K) ℂ Γ(C.X, curveOpen C W) Γ(Xσ, fibreOpen C σ W) :=
  complexFibreAffine_isPushout C₀ σ (curveOpen C W) (hW.preimage C.embedding)

/-- The adjunction derivation of `Γ(X_σ, ι⁻¹(X ∩ W))`. -/
def fibreJacobian (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1)) {W : (P).Opens}
    (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) :
    letI := affineSectionAlgebra (complexFibreMap C₀ σ) (fibreOpen C σ W)
    Derivation ℂ Γ(Xσ, fibreOpen C σ W) Γ(Xσ, fibreOpen C σ W) :=
  letI := fibreSectionAlgebra C₀ σ (curveOpen C W)
  letI := fibreArithAlgebra C₀ σ (curveOpen C W)
  letI : Algebra (𝓞 K) Γ(C.X, curveOpen C W) := affineScalarAlgebra C₀ (curveOpen C W)
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineSectionAlgebra (complexFibreMap C₀ σ) (fibreOpen C σ W)
  haveI := complexFibreAffine_isScalarTower_arith C₀ σ (curveOpen C W)
  haveI := complexFibreAffine_isScalarTower_complex C₀ σ (curveOpen C W) (hW.preimage C.embedding)
  haveI := fibre_isPushout C σ W hW
  pushoutDerivation (k := 𝓞 K) (S := Γ(C.X, curveOpen C W))
    ((Algebra.linearMap Γ(C.X, curveOpen C W) Γ(Xσ, fibreOpen C σ W)).compDer
      (curveJacobian C j a hW hj ha))

theorem fibreJacobian_apply (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (r : Γ(P, W)) :
    fibreJacobian C σ j a hW hj ha (ambientToFibre C σ W le_rfl r) =
      ambientToFibre C σ W le_rfl (ambientJacobian C j a hj ha r) := by
  letI := fibreSectionAlgebra C₀ σ (curveOpen C W)
  letI := fibreArithAlgebra C₀ σ (curveOpen C W)
  letI : Algebra (𝓞 K) Γ(C.X, curveOpen C W) := affineScalarAlgebra C₀ (curveOpen C W)
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineSectionAlgebra (complexFibreMap C₀ σ) (fibreOpen C σ W)
  haveI := complexFibreAffine_isScalarTower_arith C₀ σ (curveOpen C W)
  haveI := complexFibreAffine_isScalarTower_complex C₀ σ (curveOpen C W) (hW.preimage C.embedding)
  haveI := fibre_isPushout C σ W hW
  have h1 : ambientToFibre C σ W le_rfl r =
      algebraMap Γ(C.X, curveOpen C W) Γ(Xσ, fibreOpen C σ W) (C.embedding.app W r) := by
    simp only [ambientToFibre, RingHom.comp_apply, resO]
    simp
    rfl
  have h2 : ambientToFibre C σ W le_rfl (ambientJacobian C j a hj ha r) =
      algebraMap Γ(C.X, curveOpen C W) Γ(Xσ, fibreOpen C σ W)
        (C.embedding.app W (ambientJacobian C j a hj ha r)) := by
    simp only [ambientToFibre, RingHom.comp_apply, resO]
    simp
    rfl
  rw [h1, h2]
  unfold fibreJacobian
  rw [pushoutDerivation_algebraMap]
  change algebraMap Γ(C.X, curveOpen C W) Γ(Xσ, fibreOpen C σ W)
    (curveJacobian C j a hW hj ha (C.embedding.app W r)) = _
  rw [curveJacobian_apply]


theorem fibreOpen_isAffine (W : (P).Opens) (hW : IsAffineOpen W) :
    IsAffineOpen (fibreOpen C σ W) :=
  complexFibreAffine_isAffineOpen C₀ σ (curveOpen C W) (hW.preimage C.embedding)

theorem fibre_basicOpen_isScalarTower (W : (P).Opens) (g : Γ(Xσ, fibreOpen C σ W)) :
    letI := affineSectionAlgebra (complexFibreMap C₀ σ) (fibreOpen C σ W)
    letI := affineSectionAlgebra (complexFibreMap C₀ σ) ((Xσ).basicOpen g)
    IsScalarTower ℂ Γ(Xσ, fibreOpen C σ W) Γ(Xσ, (Xσ).basicOpen g) := by
  letI := affineSectionAlgebra (complexFibreMap C₀ σ) (fibreOpen C σ W)
  letI := affineSectionAlgebra (complexFibreMap C₀ σ) ((Xσ).basicOpen g)
  refine IsScalarTower.of_algebraMap_eq fun z => ?_
  exact (congrArg (fun φ => φ.hom z)
    (affineSectionScalarMap_restrict (complexFibreMap C₀ σ) ((Xσ).basicOpen_le g))).symm

/-- A derivation of `Γ(X_σ, Z)` is an adjunction derivation for `(j, a, W)` if it is
`ambientJacobian C j a` on pulled-back ambient sections. -/
def IsAdjunctionDerivation (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) {Z : (Xσ).Opens} (hZ : Z ≤ fibreOpen C σ W)
    (δ : letI := affineSectionAlgebra (complexFibreMap C₀ σ) Z
      Derivation ℂ Γ(Xσ, Z) Γ(Xσ, Z)) : Prop :=
  ∀ r : Γ(P, W), δ (ambientToFibre C σ W hZ r) =
    ambientToFibre C σ W hZ (ambientJacobian C j a hj ha r)

/-- **Existence** on every basic open of `ι⁻¹(X ∩ W)`. -/
theorem exists_isAdjunctionDerivation (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (g : Γ(Xσ, fibreOpen C σ W)) :
    ∃ δ, IsAdjunctionDerivation C σ j a hj ha ((Xσ).basicOpen_le g) δ := by
  letI := affineSectionAlgebra (complexFibreMap C₀ σ) (fibreOpen C σ W)
  letI := affineSectionAlgebra (complexFibreMap C₀ σ) ((Xσ).basicOpen g)
  haveI := fibre_basicOpen_isScalarTower C σ W g
  haveI := (fibreOpen_isAffine C σ W hW).isLocalization_basicOpen g
  refine ⟨localizationDerivation (Submonoid.powers g)
    ((Algebra.linearMap Γ(Xσ, fibreOpen C σ W) Γ(Xσ, (Xσ).basicOpen g)).compDer
      (fibreJacobian C σ j a hW hj ha)), fun r => ?_⟩
  have e : ∀ x : Γ(P, W), ambientToFibre C σ W ((Xσ).basicOpen_le g) x =
      algebraMap Γ(Xσ, fibreOpen C σ W) Γ(Xσ, (Xσ).basicOpen g)
        (ambientToFibre C σ W le_rfl x) := fun x => by
    rw [← ambientToFibre_restrict C σ W le_rfl ((Xσ).basicOpen_le g)]
    rfl
  rw [e, e, localizationDerivation_algebraMap]
  change algebraMap _ _ (fibreJacobian C σ j a hW hj ha (ambientToFibre C σ W le_rfl r)) = _
  rw [fibreJacobian_apply]

/-- **Uniqueness**: derivations of a basic open of `ι⁻¹(X ∩ W)` are determined on pulled-back
ambient sections. -/
theorem derivation_ext_fibre {W : (P).Opens} (hW : IsAffineOpen W) (g : Γ(Xσ, fibreOpen C σ W))
    {M : Type*} [AddCommGroup M] [Module Γ(Xσ, (Xσ).basicOpen g) M] [Module ℂ M]
    [IsScalarTower ℂ Γ(Xσ, (Xσ).basicOpen g) M]
    (d₁ d₂ : Derivation ℂ Γ(Xσ, (Xσ).basicOpen g) M)
    (h : ∀ r : Γ(P, W), d₁ (ambientToFibre C σ W ((Xσ).basicOpen_le g) r) =
      d₂ (ambientToFibre C σ W ((Xσ).basicOpen_le g) r)) : d₁ = d₂ := by
  letI := fibreSectionAlgebra C₀ σ (curveOpen C W)
  letI := fibreArithAlgebra C₀ σ (curveOpen C W)
  letI : Algebra (𝓞 K) Γ(C.X, curveOpen C W) := affineScalarAlgebra C₀ (curveOpen C W)
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineSectionAlgebra (complexFibreMap C₀ σ) (fibreOpen C σ W)
  letI := affineSectionAlgebra (complexFibreMap C₀ σ) ((Xσ).basicOpen g)
  haveI := complexFibreAffine_isScalarTower_arith C₀ σ (curveOpen C W)
  haveI := complexFibreAffine_isScalarTower_complex C₀ σ (curveOpen C W) (hW.preimage C.embedding)
  haveI hpo := fibre_isPushout C σ W hW
  haveI := fibre_basicOpen_isScalarTower C σ W g
  haveI := (fibreOpen_isAffine C σ W hW).isLocalization_basicOpen g
  apply derivation_ext_of_isLocalization (Submonoid.powers g)
  intro b
  induction b using hpo.out.inductionOn with
  | zero => simp
  | tmul s =>
    obtain ⟨r, rfl⟩ := C.embedding.app_surjective W hW s
    have e : algebraMap Γ(Xσ, fibreOpen C σ W) Γ(Xσ, (Xσ).basicOpen g)
        ((IsScalarTower.toAlgHom (𝓞 K) Γ(C.X, curveOpen C W) Γ(Xσ, fibreOpen C σ W)).toLinearMap
          (C.embedding.app W r)) = ambientToFibre C σ W ((Xσ).basicOpen_le g) r := rfl
    rw [e]; exact h r
  | smul z b e =>
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
      d₁.map_smul, d₂.map_smul, e]
  | add b₁ b₂ e₁ e₂ => rw [map_add, d₁.map_add, d₂.map_add, e₁, e₂]

end ArithCoh.Jorgenson.OmegaAdjKaehler
