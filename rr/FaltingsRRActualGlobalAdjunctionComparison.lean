import FaltingsRRActualNativeFibreDerivations
import FaltingsRRActualGlobalJacobianAPI

/-!
# Restriction and comparison of adjunction derivations

`ambientJacobian_restrict`: the arithmetic Jacobian commutes with restriction.
`isAdjunctionDerivation_compare`: two adjunction derivations `(j,a)`, `(k,b)` on a common
basic open differ by the pulled-back factor `T_{ab} · det A_{jk}` (`PNTwist (-N-1)` cocycle
times the atlas equation determinant) — the `omegaAdj` frame transition.
`isAdjunctionDerivation_restrict`: an adjunction derivation restricts to the adjunction
derivation of any smaller open.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Curves

open ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates
namespace ArithCoh.Jorgenson.OmegaAdjKaehler

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)

local notation "P" => space (𝓞 K) C.dimension
local notation "π" => structureMap (𝓞 K) C.dimension

theorem ambient_pmap_D {W W' : (P).Opens} (hWW : W' ≤ W) (x : Γ(P, W)) :
    letI := ambientAlgebra C W
    letI := ambientAlgebra C W'
    AnthropicKaehlerSmoothBasis.pmap π hWW (KaehlerDifferential.D (𝓞 K) Γ(P, W) x) =
      KaehlerDifferential.D (𝓞 K) Γ(P, W') (resO hWW x) := by
  letI := ambientAlgebra C W
  letI := ambientAlgebra C W'
  letI : Algebra Γ(P, W) Γ(P, W') := (resO hWW).toAlgebra
  letI : IsScalarTower (𝓞 K) Γ(P, W) Γ(P, W') :=
    IsScalarTower.of_algebraMap_eq fun a =>
      AnthropicKaehlerSmoothBasis.algebraMap_sections_eq π hWW a
  change KaehlerDifferential.map (𝓞 K) (𝓞 K) Γ(P, W) Γ(P, W')
    (KaehlerDifferential.D (𝓞 K) Γ(P, W) x) = _
  rw [KaehlerDifferential.map_D]
  rfl

theorem atlasEquationFamilyOn_restrict (j : C.regularImmersion.ι) {W W' : (P).Opens}
    (hWW : W' ≤ W) (hj : W ≤ C.regularImmersion.U j) (b : Fin C.codimension) :
    residueAtlasEquationFamilyOn C j (hWW.trans hj) b =
      resO hWW (residueAtlasEquationFamilyOn C j hj b) := by
  change resO (hWW.trans hj) _ = resO hWW (resO hj _)
  rw [resO_resO]

theorem ambientVol_restrict (a : Fin (C.dimension + 1)) {W W' : (P).Opens} (hWW : W' ≤ W)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (v : Fin C.dimension → (letI := ambientAlgebra C W; KaehlerDifferential (𝓞 K) Γ(P, W))) :
    letI := ambientAlgebra C W
    letI := ambientAlgebra C W'
    resO hWW (ambientVol C a ha (exteriorPower.ιMulti Γ(P, W) C.dimension v)) =
      ambientVol C a (hWW.trans ha) (exteriorPower.ιMulti Γ(P, W') C.dimension
        (fun i => AnthropicKaehlerSmoothBasis.pmap π hWW (v i))) := by
  letI := ambientAlgebra C W
  letI := ambientAlgebra C W'
  rw [ambientVol_ιMulti, ambientVol_ιMulti]
  have h := projectiveSignedExteriorCoordinate_restrict (𝓞 K) C.dimension a ha hWW
    (exteriorPower.ιMulti Γ(P, W) C.dimension (fun i => (π).kaehlerToSections W (v i)))
  refine h.symm.trans ?_
  congr 1
  refine (PresheafOfModules.exteriorPower_map_ιMulti C.dimension _ (homOfLE hWW).op _).trans ?_
  congr 1
  funext i
  exact AnthropicKaehlerSmoothBasis.res_toSh π hWW (v i)

/-- **Restriction compatibility** of the arithmetic Jacobian. -/
theorem ambientJacobian_restrict (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W W' : (P).Opens} (hWW : W' ≤ W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (r : Γ(P, W)) :
    resO hWW (ambientJacobian C j a hj ha r) =
      ambientJacobian C j a (hWW.trans hj) (hWW.trans ha) (resO hWW r) := by
  letI := ambientAlgebra C W
  letI := ambientAlgebra C W'
  simp only [ambientJacobian, jacobianDerivation_apply, jacobianWedge,
    AlternatingMap.curryLeft_apply_apply, wedgeAlt_apply]
  rw [ambientVol_restrict]
  congr 2
  funext i
  refine Fin.cases ?_ (fun k => ?_) (finCongr C.codimension_add_one.symm i)
  · simp only [Matrix.cons_val_zero]
    exact ambient_pmap_D C hWW r
  · simp only [Matrix.cons_val_succ]
    exact (ambient_pmap_D C hWW _).trans
      (congrArg _ (atlasEquationFamilyOn_restrict C j hWW hj k).symm)


variable (σ : K →+* ℂ)

local notation "Xσ" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "C₀" => C.toProjectiveFlatRelativeCurve

local instance : IsClosedImmersion C.embedding := C.closed

local instance fibreComplexAlgebra' (Z : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, Z) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Z

theorem ambientToFibre_eq_of_embedding {W : (P).Opens} {Z : (Xσ).Opens}
    (hZ : Z ≤ fibreOpen C σ W) {x y : Γ(P, W)} (h : C.embedding.app W x = C.embedding.app W y) :
    ambientToFibre C σ W hZ x = ambientToFibre C σ W hZ y := by
  simp only [ambientToFibre, RingHom.comp_apply]
  rw [h]

/-- **Comparison** of two adjunction derivations on a common open: the factor is the
`omegaAdj` frame transition (equation determinant times `PNTwist (-N-1)` coefficient). -/
theorem isAdjunctionDerivation_compare (j k : C.regularImmersion.ι) (a b : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (hk : W ≤ C.regularImmersion.U k) (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (hb : W ≤ standardOpen (𝓞 K) C.dimension b) (g : Γ(Xσ, fibreOpen C σ W))
    (δ₁ δ₂ : Derivation ℂ Γ(Xσ, (Xσ).basicOpen g) Γ(Xσ, (Xσ).basicOpen g))
    (h₁ : IsAdjunctionDerivation C σ j a hj ha ((Xσ).basicOpen_le g) δ₁)
    (h₂ : IsAdjunctionDerivation C σ k b hk hb ((Xσ).basicOpen_le g) δ₂) :
    δ₁ = ambientToFibre C σ W ((Xσ).basicOpen_le g)
      (resO (le_inf ha hb)
          ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition a b) *
        (nativeAtlasEquationMatrix C j k hW hj hk).det) • δ₂ := by
  apply derivation_ext_fibre C σ hW g
  intro r
  rw [h₁, Derivation.smul_apply, h₂, smul_eq_mul, ← map_mul]
  apply ambientToFibre_eq_of_embedding
  rw [ambientJacobian_chart C j a b hj ha hb, map_mul, map_mul, map_mul,
    ambientJacobian_equations C j k b hW hj hk hb, map_mul]
  ring

/-- **Restriction** of adjunction derivations to smaller opens. -/
theorem isAdjunctionDerivation_restrict (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {V W : (P).Opens} (hV : IsAffineOpen V) (hWV : W ≤ V) (hj : V ≤ C.regularImmersion.U j)
    (ha : V ≤ standardOpen (𝓞 K) C.dimension a) (g : Γ(Xσ, fibreOpen C σ V))
    (δ : Derivation ℂ Γ(Xσ, (Xσ).basicOpen g) Γ(Xσ, (Xσ).basicOpen g))
    (hδ : IsAdjunctionDerivation C σ j a hj ha ((Xσ).basicOpen_le g) δ)
    {Z : (Xσ).Opens} (hZ : Z ≤ (Xσ).basicOpen g) (hZW : Z ≤ fibreOpen C σ W)
    (δ' : Derivation ℂ Γ(Xσ, Z) Γ(Xσ, Z))
    (hδ' : IsAdjunctionDerivation C σ j a (hWV.trans hj) (hWV.trans ha) hZW δ')
    (x : Γ(Xσ, (Xσ).basicOpen g)) : resO hZ (δ x) = δ' (resO hZ x) := by
  letI : Algebra Γ(Xσ, (Xσ).basicOpen g) Γ(Xσ, Z) := (resO hZ).toAlgebra
  haveI : IsScalarTower ℂ Γ(Xσ, (Xσ).basicOpen g) Γ(Xσ, Z) :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (congrArg (fun φ => φ.hom z) (affineSectionScalarMap_restrict (complexFibreMap C₀ σ) hZ)).symm
  let d₁ : Derivation ℂ Γ(Xσ, (Xσ).basicOpen g) Γ(Xσ, Z) :=
    (Algebra.linearMap Γ(Xσ, (Xσ).basicOpen g) Γ(Xσ, Z)).compDer δ
  let d₂ : Derivation ℂ Γ(Xσ, (Xσ).basicOpen g) Γ(Xσ, Z) :=
    δ'.compAlgebraMap Γ(Xσ, (Xσ).basicOpen g)
  have hd : d₁ = d₂ := by
    apply derivation_ext_fibre C σ hV g
    intro r
    change resO hZ (δ (ambientToFibre C σ V _ r)) = δ' (resO hZ (ambientToFibre C σ V _ r))
    rw [hδ, ambientToFibre_restrict, ambientToFibre_restrict]
    have e1 := ambientToFibre_ambient C σ hWV hZW r
    have e2 := ambientToFibre_ambient C σ hWV hZW (ambientJacobian C j a hj ha r)
    rw [← e1, hδ', ← ambientJacobian_restrict C j a hWV hj ha, e2]
  exact congrArg (fun d => d x) hd

end ArithCoh.Jorgenson.OmegaAdjKaehler
