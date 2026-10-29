import FaltingsRRActualResidueSupportFramePoint

/-! Actual scheme scalar evaluation equals SAME generic-field embedding.
Immediate consumer: original point-fibre coefficient/J residue and SAME-e
native norm comparison in intrinsic arithmetic-surface Faltings--RR. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResiduePointScalarEvaluation
private theorem eval_from_fraction {B R L T : Type} [CommRing B] [IsDomain B]
    [CommRing R] [Field L] [Field T] [Algebra B L] [IsFractionRing B L]
    (res : B →+* R) (η : R →+* L) (hηinj : Function.Injective η)
    (τ : L →+* T) (ev : R →+* T)
    (hη : ∀ b,η (res b) = algebraMap B L b)
    (hev : ∀ b,ev (res b) = τ (algebraMap B L b)) (x : R) : ev x = τ (η x) := by
  obtain ⟨b,d,hd,hx⟩ := IsFractionRing.div_surjective (A := B) (η x)
  have hd0 : algebraMap B L d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hm : res d * x = res b := by
    apply hηinj
    rw [map_mul,hη,hη,← hx]
    exact mul_div_cancel₀ _ hd0
  have hne : ev (res d) ≠ 0 := by
    rw [hev]
    exact (map_ne_zero τ).mpr hd0
  apply mul_left_cancel₀ hne
  calc
    _ = ev (res b) := by rw [← map_mul,hm]
    _ = τ (η (res b)) := by rw [hη,hev]
    _ = τ (η (res d * x)) := by rw [hm]
    _ = _ := by rw [map_mul,map_mul,hη,← hev]

private theorem affinePoint_eval {X : Scheme.{0}} [IsAffine X]
    (φ : Γ(X,⊤) →+* ℂ) (b : Γ(X,⊤)) :
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      ((Spec.map (CommRingCat.ofHom φ) ≫ X.isoSpec.inv).appTop b) = φ b := by
  have hi : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X,⊤)).inv := by
    change (inv X.toSpecΓ).appTop = _
    simp
  have hm : (Spec.map (CommRingCat.ofHom φ) ≫ X.isoSpec.inv).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = CommRingCat.ofHom φ := by
    rw [Scheme.Hom.comp_appTop,hi,← Scheme.ΓSpecIso_inv_naturality]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hc : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv := by
    have hInv : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv =
        (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom := by
      rw [Scheme.ΓSpecIso_inv,StructureSheaf.globalSectionsIso_hom]
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).mp
    rw [Iso.inv_hom_id,hInv,Iso.hom_inv_id]
  rw [hc] at hm
  exact ConcreteCategory.congr_hom hm b
end ResiduePointScalarEvaluation

attribute [local instance] coordinateAlgebra
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance pointScalarGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance pointScalarGenericRightAlgebra : Algebra Γ(E.D,⊤)
    (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  Algebra.TensorProduct.rightAlgebra

/-- Original scheme map evaluation on ANY actual nonempty divisor open. -/
def actualHorizontalResidueOpenPointEvaluation (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) (U : E.D.Opens) [Nonempty U] :
    Γ(E.D,U) →+* ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom.comp
    ((actualHorizontalResidueDivisorPoint C E σ i).appLE U ⊤
      (fun x _ => actualHorizontalResidueDivisorPoint_range_open C E σ i U ⟨x,rfl⟩)).hom

/-- Exact original affine coordinate map on global sections,not an
independently supplied embedding/evaluation normalization. -/
theorem actualHorizontalResidueOpenPointEvaluation_global (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) (U : E.D.Opens) [Nonempty U]
    (b : Γ(E.D,⊤)) :
    actualHorizontalResidueOpenPointEvaluation C E σ i U
      (E.D.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b) =
      actualHorizontalResidueSupportCoordinateMap C E σ i b := by
  let p := actualHorizontalResidueDivisorPoint C E σ i
  let hr : ⊤ ≤ p ⁻¹ᵁ U := fun x _ =>
    actualHorizontalResidueDivisorPoint_range_open C E σ i U ⟨x,rfl⟩
  have hn := ConcreteCategory.congr_hom
    (p.map_appLE hr (homOfLE (le_top : U ≤ ⊤)).op) b
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    (p.appLE U ⊤ hr (E.D.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b)) = _
  rw [show p.appLE U ⊤ hr (E.D.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b) =
      p.appTop b from hn]
  exact ResiduePointScalarEvaluation.affinePoint_eval _ b

/-- The actual scheme evaluation on every nonempty original open is EXACTLY
the SAME generic embedding used by actual trace and native determinant.
All original-map/denominator compatibility is produced,not a hypothesis. -/
theorem actualHorizontalResidueOpenPointEvaluation_eq_embedding (σ : K →+* ℂ)
    (i : actualHorizontalResidueSupportIndex C E σ) (U : E.D.Opens) [Nonempty U]
    (r : Γ(E.D,U)) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResidueOpenPointEvaluation C E σ i U r =
      actualHorizontalResidueSupportEmbedding C E σ i (actualHorizontalOpenToGeneric C E U r) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI := actualHorizontalGenericField_isFractionRing C E
  apply ResiduePointScalarEvaluation.eval_from_fraction
    (E.D.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    (actualHorizontalOpenToGeneric C E U)
    (actualHorizontalOpenToGeneric_injective C E U)
    (actualHorizontalResidueSupportEmbedding C E σ i).toRingHom
    (actualHorizontalResidueOpenPointEvaluation C E σ i U)
  · intro b
    exact actualHorizontalOpenToGeneric_global_restriction C E U b
  · intro b
    exact actualHorizontalResidueOpenPointEvaluation_global C E σ i U b

/-- The actual ORIGINAL Jacobian section evaluates nonzero at EVERY produced
complex support point. Its generic nonvanishing is produced,not assumed. -/
theorem actualHorizontalResidueJacobian_point_ne_zero
    (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ) :
    actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
      (actualHorizontalResidueJacobian C E k V hV hj ha) ≠ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [actualHorizontalResidueOpenPointEvaluation_eq_embedding]
  exact (map_ne_zero (actualHorizontalResidueSupportEmbedding C E σ i).toRingHom).mpr
    (actualHorizontalRationalResidueJacobian_ne_zero C E V k hV hj ha)

end ArithCoh.Faltings.RiemannRochConstruction
