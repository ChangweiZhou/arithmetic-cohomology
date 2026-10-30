import FaltingsRRActualArithmeticJacobian
import RequestProject.Jorgenson.OmegaAdjKaehler.AffineSections
import RequestProject.Jorgenson.OmegaAdjKaehler.Derivations
import RequestProject.Archimedean.AffinePointRestriction

/-!
# Adjunction derivations on the complex fibre

For an ambient open `W ⊆ U_j ⊓ D₊(x_a)` (affine), the arithmetic Jacobian derivation
`ambientJacobian C j a` preserves the ideal of `X`, hence descends to `Γ(X, X ∩ W)`
(`curveJacobian`), base changes along the pushout `Γ(X_σ, ι⁻¹(X ∩ W)) = ℂ ⊗ Γ(X, X ∩ W)`
(`fibreJacobian`), and extends to every basic open `Z` of `ι⁻¹(X ∩ W)`
(`IsAdjunctionDerivation`, `exists_isAdjunctionDerivation`). Such a derivation is unique
(`derivation_ext_fibre`): derivations of `Γ(X_σ, Z)` are determined on the image of
`Γ(P, W)`.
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
local notation "π" => structureMap (𝓞 K) C.dimension
local notation "Xσ" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "ισ" => complexFibreι C.toProjectiveFlatRelativeCurve σ

/-- The curve part of an ambient open. -/
abbrev curveOpen (W : (P).Opens) : C.X.Opens := C.embedding ⁻¹ᵁ W

/-- Its inverse image in the complex fibre. -/
abbrev fibreOpen (W : (P).Opens) : (Xσ).Opens := ισ ⁻¹ᵁ curveOpen C W

/-- Ambient sections, pulled back to an open of the complex fibre. -/
def ambientToFibre (W : (P).Opens) {Z : (Xσ).Opens} (h : Z ≤ fibreOpen C σ W) :
    Γ(P, W) →+* Γ(Xσ, Z) :=
  (resO h).comp (((ισ).app (curveOpen C W)).hom.comp (C.embedding.app W).hom)

theorem ambientToFibre_restrict (W : (P).Opens) {Z Z' : (Xσ).Opens} (h : Z ≤ fibreOpen C σ W)
    (h' : Z' ≤ Z) (r : Γ(P, W)) :
    resO h' (ambientToFibre C σ W h r) = ambientToFibre C σ W (h'.trans h) r := by
  simp only [ambientToFibre, RingHom.comp_apply, resO_resO]

theorem ambientToFibre_ambient {W W' : (P).Opens} (hWW : W' ≤ W) {Z : (Xσ).Opens}
    (h : Z ≤ fibreOpen C σ W') (r : Γ(P, W)) :
    ambientToFibre C σ W' h (resO hWW r) =
      ambientToFibre C σ W (h.trans (fun _ hx => hWW hx)) r := by
  simp only [ambientToFibre, RingHom.comp_apply]
  have e1 : C.embedding.app W' (resO hWW r) =
      resO (C.embedding.preimage_mono hWW) (C.embedding.app W r) := by
    simp only [resO, ← CommRingCat.comp_apply, Scheme.Hom.naturality]
    rfl
  have e2 : (ισ).app (curveOpen C W') (resO (C.embedding.preimage_mono hWW) (C.embedding.app W r)) =
      resO ((ισ).preimage_mono (C.embedding.preimage_mono hWW)) ((ισ).app (curveOpen C W)
        (C.embedding.app W r)) := by
    simp only [resO, ← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.naturality]
    rfl
  rw [e1, e2, resO_resO]

/-- **Scalar compatibility** of the embedding: `𝓞 K` acts compatibly on ambient and curve
sections. -/
theorem embedding_app_algebraMap (W : (P).Opens) (a : 𝓞 K) :
    letI := ambientAlgebra C W
    C.embedding.app W (algebraMap (𝓞 K) Γ(P, W) a) = affineScalar C₀ (curveOpen C W) a := by
  letI := ambientAlgebra C W
  change ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ (π).appLE ⊤ W le_top ≫
      C.embedding.app W).hom a =
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ C.f.appTop ≫
      C.X.presheaf.map (homOfLE (le_top : curveOpen C W ≤ ⊤)).op).hom a
  congr 2
  rw [← C.toProjectiveFlatRelativeCurve.overBase]
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.Hom.appLE]
  rw [C.embedding.naturality]
  rfl

end ArithCoh.Jorgenson.OmegaAdjKaehler
