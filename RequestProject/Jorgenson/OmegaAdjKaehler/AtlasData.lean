import RequestProject.Jorgenson.OmegaAdjKaehler.OmegaAdjFrames
import RequestProject.Jorgenson.ForwardDeligneDualLineKaehler

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Curves ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Jorgenson.OmegaAdjKaehler

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))


local instance atlasComplexAlgebra (Z : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, Z) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Z

local instance : IsClosedImmersion C.embedding := C.closed

local instance atlasPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ

/-- **Adjunction chart at `c`**: charts `j`, `a`, an affine ambient `V ⊆ U_j ∩ D₊(x_a)`, a basic
open `D(g) ∋ c` of `ι⁻¹(X ∩ V)` inside the chosen coordinate chart of `c`, an adjunction
derivation `δ` on it, and the **nondegeneracy** `δ(φ_c)(c) ≠ 0` (as membership of `c` in
`D(δ φ_c)`). -/
structure AdjunctionChart (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) where
  j : C.regularImmersion.ι
  a : Fin (C.dimension + 1)
  V : (space (𝓞 K) C.dimension).Opens
  hV : IsAffineOpen V
  hj : V ≤ C.regularImmersion.U j
  ha : V ≤ standardOpen (𝓞 K) C.dimension a
  g : Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), fibreOpen C σ V)
  hφ : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen g ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).affineOpen
  δ : Derivation ℂ Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen g) Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen g)
  hδ : IsAdjunctionDerivation C σ j a hj ha (((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen_le g) δ
  mem : c.val default ∈ ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen
    (δ (affineSectionRestriction hφ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate))

namespace AdjunctionChart

variable {C σ hSmooth} {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ} (D : AdjunctionChart C σ hSmooth c)

/-- `u_c = δ(φ_c)`. -/
def u : Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen D.g) :=
  D.δ (affineSectionRestriction D.hφ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate)

/-- The frame domain `D(u_c)`. -/
def dom : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).Opens := ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen D.u

theorem mem_dom : c.val default ∈ D.dom := by
  unfold dom u
  exact D.mem

theorem dom_le : D.dom ≤ ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen D.g := ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen_le D.u

theorem dom_le_omega : D.dom ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ
    (conormalCover C D.j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension D.a) :=
  fun x hx => by
    have h := ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen_le D.g (D.dom_le hx)
    exact ⟨D.hj h, D.ha h⟩

theorem isUnit_u : IsUnit (resO D.dom_le D.u) :=
  ((complexFibre C.toProjectiveFlatRelativeCurve σ)).toRingedSpace.isUnit_res_basicOpen D.u

/-- The frame of `complexLine (omegaAdj C)` at `c`: the pulled-back `omegaAdj` frame with its
coordinate divided by `u_c`. -/
def frame : ModuleTrivialOn (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) D.dom :=
  scaleFrame ((fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).mono D.dom_le_omega)
    (↑(D.isUnit_u.unit⁻¹)) (↑D.isUnit_u.unit) (by simp)


theorem u_restrict {W : (space (𝓞 K) C.dimension).Opens} {Z : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).Opens} (hZ : Z ≤ ((complexFibre C.toProjectiveFlatRelativeCurve σ)).basicOpen D.g) (hZW : Z ≤ fibreOpen C σ W)
    (hWV : W ≤ D.V) (δ' : Derivation ℂ Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z) Γ((complexFibre C.toProjectiveFlatRelativeCurve σ), Z))
    (hδ' : IsAdjunctionDerivation C σ D.j D.a (hWV.trans D.hj) (hWV.trans D.ha) hZW δ') :
    resO hZ D.u = δ' (affineSectionRestriction (hZ.trans D.hφ)
      (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate) := by
  rw [u, isAdjunctionDerivation_restrict C σ D.j D.a D.hV hWV D.hj D.ha D.g D.δ D.hδ hZ hZW δ' hδ']
  congr 1
  change resO hZ (resO D.hφ _) = resO _ _
  rw [resO_resO]

end AdjunctionChart


theorem appLE_eq_resO {X Y : Scheme.{0}} (f : X ⟶ Y) {U U' : Y.Opens} {V : X.Opens}
    (hU' : U' ≤ U) (e : V ≤ f ⁻¹ᵁ U') (x : Γ(Y, U)) :
    f.appLE U V (e.trans (f.preimage_mono hU')) x = resO e (f.app U' (resO hU' x)) := by
  simp only [resO, Scheme.Hom.appLE, ← CommRingCat.comp_apply, Category.assoc]
  rw [Scheme.Hom.naturality_assoc, ← Functor.map_comp]
  rfl

/-- The pulled-back `omegaAdj` frames have transition `ρ(T_{ab} det A_{jk})` on `Z`. -/
theorem fibre_omegaAdjFrame_transition (j k : C.regularImmersion.ι) (a b : Fin (C.dimension + 1))
    {W : (space (𝓞 K) C.dimension).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (hk : W ≤ C.regularImmersion.U k) (ha : W ≤ standardOpen (𝓞 K) C.dimension a)
    (hb : W ≤ standardOpen (𝓞 K) C.dimension b) {Z : ((complexFibre C.toProjectiveFlatRelativeCurve σ)).Opens} (hZW : Z ≤ fibreOpen C σ W)
    (h₁ : Z ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ
      (conormalCover C j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension a))
    (h₂ : Z ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ
      (conormalCover C k ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension b)) :
    lineTransition (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C j a)) (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C k b))
        Z h₁ h₂ =
      ambientToFibre C σ W hZW (resO (le_inf ha hb)
          ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition a b) *
        (atlasEquationMatrix C.regularImmersion j k hW hj hk).det) := by
  have hO : C.embedding ⁻¹ᵁ W ≤ (conormalCover C j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension a) ⊓
      (conormalCover C k ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension b) :=
    le_inf (le_inf (C.embedding.preimage_mono hj) (C.embedding.preimage_mono ha))
      (le_inf (C.embedding.preimage_mono hk) (C.embedding.preimage_mono hb))
  unfold fibreFrame
  rw [lineTransition_pullbackCoordinates]
  have := appLE_eq_resO (complexFibreι C.toProjectiveFlatRelativeCurve σ) hO hZW
    (lineTransition (omegaAdjFrame C j a) (omegaAdjFrame C k b) _ inf_le_left inf_le_right)
  refine this.trans ?_
  rw [lineTransition_res, omegaAdjFrame_transition C j k a b hW hj hk ha hb]
  rfl


attribute [irreducible] AdjunctionChart.dom AdjunctionChart.frame

end ArithCoh.Jorgenson.OmegaAdjKaehler
