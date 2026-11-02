import FaltingsOrderedRelativeCechComparison

/-! Actual affine-base restriction coherence for the constructed relative Čech chain comparison. -/
noncomputable section
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.PNSerre
open scoped TensorProduct
namespace ArithCoh.Archimedean.H1BaseChange.RelativeCech
variable {R : Type} [CommRing R] {X Y : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
  (E : X.Modules) {ι : Type} [LinearOrder ι] (O : OpenSys X.toTopCat ι)
variable [Fintype ι]
  (hO : ∀ I : Finset ι, I.Nonempty → IsAffineOpen (O.O I))
  (hE : ∀ (I : Finset ι) (hI : I.Nonempty),
    (E.restrict (hO I hI).fromSpec).IsQuasicoherent)

/-- Restriction of actual rectangle cochains along an inclusion of base opens.
This is additive, and its scalar variance is the actual ring restriction. -/
def baseRestriction {V' V : Y.Opens} (h : V' ≤ V) (q : ℕ) :
    concentratedCochains (rectangleSystem f g E O V) (q+1) →+
      concentratedCochains (rectangleSystem f g E O V') (q+1) where
  toFun c := ⟨fun I => (RelativeRectangle.coefficient f g E).presheaf.map
      (homOfLE (show RelativeRectangle.rectangle f g (O.O I) V' ≤
        RelativeRectangle.rectangle f g (O.O I) V from
          inf_le_inf le_rfl ((RelativeRectangle.projection f g).preimage_mono h))).op
        (c.val I), by
    intro I hI
    change (RelativeRectangle.coefficient f g E).presheaf.map _ (c.val I) = 0
    rw [c.property I hI, map_zero]⟩
  map_zero' := by apply Subtype.ext; funext I; exact map_zero _
  map_add' c d := by apply Subtype.ext; funext I; exact map_add _ _ _

omit [Fintype ι] in
/-- Base-open restriction is a map of the actual Čech cochain complexes. -/
theorem baseRestriction_d {V' V : Y.Opens} (h : V' ≤ V) (q : ℕ)
    (c : concentratedCochains (rectangleSystem f g E O V) (q+1)) :
    baseRestriction f g E O h (q+1)
        (concentratedDifferential (rectangleSystem f g E O V) (q+1) c) =
      concentratedDifferential (rectangleSystem f g E O V') (q+1)
        (baseRestriction f g E O h q c) := by
  apply Subtype.ext
  funext J
  change (RelativeRectangle.coefficient f g E).presheaf.map _
      ((rectangleSystem f g E O V).d c.val J) =
    (rectangleSystem f g E O V').d (baseRestriction f g E O h q c).val J
  simp only [System.d_apply, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change (RelativeRectangle.coefficient f g E).presheaf.map _
      ((RelativeRectangle.coefficient f g E).presheaf.map _ _) =
    (RelativeRectangle.coefficient f g E).presheaf.map _
      ((RelativeRectangle.coefficient f g E).presheaf.map _ _)
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

omit [Fintype ι] in
/-- Base restriction for the actual component equivalences, with the section
system instances fixed on both sides. -/
theorem intersectionTensorEquiv_restrict_base {V' V : Y.Opens} (h : V' ≤ V)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (I : Finset ι) (hI : I.Nonempty) :
    letI := g.sectionsAlgebra V
    letI := g.sectionsAlgebra V'
    ∀ t : Γ(Y,V) ⊗[R] (curveSystem f E O).M I,
      (RelativeRectangle.coefficient f g E).presheaf.map
          (homOfLE (show RelativeRectangle.rectangle f g (O.O I) V' ≤
            RelativeRectangle.rectangle f g (O.O I) V from
              inf_le_inf le_rfl ((RelativeRectangle.projection f g).preimage_mono h))).op
          (intersectionTensorEquiv f g E O hO hE V hV I hI t) =
        intersectionTensorEquiv f g E O hO hE V' hV' I hI
          (TensorProduct.map (affineSectionRestrictionAlgHom g h).toLinearMap
            (LinearMap.id : (curveSystem f E O).M I →ₗ[R] (curveSystem f E O).M I) t) := by
  letI := g.sectionsAlgebra V
  letI := g.sectionsAlgebra V'
  haveI := hE I hI
  intro t
  exact RelativeRectangle.tensorModuleEquiv_restrict_base f g E (O.O I)
    (hO I hI) h hV hV' t

/-- The chain comparison is natural in the affine base open, with the first
tensor factor changed by the actual structure-sheaf restriction. -/
theorem cochainTensorEquiv_restrict_base {V' V : Y.Opens} (h : V' ≤ V)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (q : ℕ) :
    letI := g.sectionsAlgebra V
    letI := g.sectionsAlgebra V'
    ∀ t : Γ(Y,V) ⊗[R] concentratedCochains (curveSystem f E O) (q+1),
      baseRestriction f g E O h q (cochainTensorEquiv f g E O hO hE V hV q t) =
        cochainTensorEquiv f g E O hO hE V' hV' q
          (TensorProduct.map (affineSectionRestrictionAlgHom g h).toLinearMap
            (LinearMap.id : concentratedCochains (curveSystem f E O) (q+1) →ₗ[R]
              concentratedCochains (curveSystem f E O) (q+1)) t) := by
  letI := g.sectionsAlgebra V
  letI := g.sectionsAlgebra V'
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    apply Subtype.ext
    funext I
    by_cases hI : I.card = q+1
    · change (RelativeRectangle.coefficient f g E).presheaf.map _
        ((cochainTensorEquiv f g E O hO hE V hV q (a ⊗ₜ[R] c)).val I) = _
      rw [cochainTensorEquiv_tmul_apply f g E O hO hE V hV q a c I hI,
        TensorProduct.map_tmul, LinearMap.id_apply,
        cochainTensorEquiv_tmul_apply f g E O hO hE V' hV' q _ c I hI]
      exact intersectionTensorEquiv_restrict_base f g E O hO hE h hV hV' I
        (Finset.card_pos.mp (by omega)) (a ⊗ₜ[R] c.val I)
    · exact (baseRestriction f g E O h q _).property I hI |>.trans
        ((cochainTensorEquiv f g E O hO hE V' hV' q _).property I hI).symm


omit [Fintype ι] in
/-- The scalar variance of base restriction is the actual coordinate-ring map. -/
theorem baseRestriction_smul {V' V : Y.Opens} (h : V' ≤ V) (q : ℕ)
    (a : Γ(Y,V)) (c : concentratedCochains (rectangleSystem f g E O V) (q+1)) :
    baseRestriction f g E O h q (a • c) =
      (Y.presheaf.map (homOfLE h).op a) • baseRestriction f g E O h q c := by
  apply Subtype.ext
  funext I
  letI : Module Γ(RelativeRectangle.total f g, RelativeRectangle.rectangle f g (O.O I) V)
      ((rectangleSystem f g E O V).M I) := inferInstanceAs
    (Module Γ(RelativeRectangle.total f g, RelativeRectangle.rectangle f g (O.O I) V)
      Γ(RelativeRectangle.coefficient f g E, RelativeRectangle.rectangle f g (O.O I) V))
  letI : Module Γ(RelativeRectangle.total f g, RelativeRectangle.rectangle f g (O.O I) V')
      ((rectangleSystem f g E O V').M I) := inferInstanceAs
    (Module Γ(RelativeRectangle.total f g, RelativeRectangle.rectangle f g (O.O I) V')
      Γ(RelativeRectangle.coefficient f g E, RelativeRectangle.rectangle f g (O.O I) V'))
  let k : RelativeRectangle.rectangle f g (O.O I) V' ⟶
      RelativeRectangle.rectangle f g (O.O I) V :=
    homOfLE (inf_le_inf le_rfl ((RelativeRectangle.projection f g).preimage_mono h))
  change (RelativeRectangle.coefficient f g E).presheaf.map k.op
      (((RelativeRectangle.projection f g).appLE V
        (RelativeRectangle.rectangle f g (O.O I) V) inf_le_right a) •
          (c.val I : Γ(RelativeRectangle.coefficient f g E, RelativeRectangle.rectangle f g (O.O I) V))) =
    ((RelativeRectangle.projection f g).appLE V'
      (RelativeRectangle.rectangle f g (O.O I) V') inf_le_right
        (Y.presheaf.map (homOfLE h).op a)) •
      (RelativeRectangle.coefficient f g E).presheaf.map k.op (c.val I)
  rw [Scheme.Modules.map_smul]
  congr 1
  have h₁ := (RelativeRectangle.projection f g).appLE_map
    (U := V) (V := RelativeRectangle.rectangle f g (O.O I) V) inf_le_right
    (homOfLE (inf_le_inf le_rfl ((RelativeRectangle.projection f g).preimage_mono h))).op
  have h₂ := (RelativeRectangle.projection f g).map_appLE
    (U := V') (V := RelativeRectangle.rectangle f g (O.O I) V') inf_le_right
    (homOfLE h).op
  exact congrArg (fun z => z.hom a) (h₁.trans h₂.symm)

omit [Fintype ι] in
/-- Identity inclusions give the actual identity restriction. -/
theorem baseRestriction_refl (V : Y.Opens) (q : ℕ)
    (c : concentratedCochains (rectangleSystem f g E O V) (q+1)) :
    baseRestriction f g E O (le_refl V) q c = c := by
  apply Subtype.ext
  funext I
  change (RelativeRectangle.coefficient f g E).presheaf.map (𝟙 _) (c.val I) = c.val I
  simp

omit [Fintype ι] in
/-- Composable base inclusions give the actual composite restriction. -/
theorem baseRestriction_comp {V'' V' V : Y.Opens} (h : V' ≤ V) (h' : V'' ≤ V')
    (q : ℕ) (c : concentratedCochains (rectangleSystem f g E O V) (q+1)) :
    baseRestriction f g E O h' q (baseRestriction f g E O h q c) =
      baseRestriction f g E O (h'.trans h) q c := by
  apply Subtype.ext
  funext I
  change (RelativeRectangle.coefficient f g E).presheaf.map _
      ((RelativeRectangle.coefficient f g E).presheaf.map _ (c.val I)) =
    (RelativeRectangle.coefficient f g E).presheaf.map _ (c.val I)
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

end ArithCoh.Archimedean.H1BaseChange.RelativeCech
