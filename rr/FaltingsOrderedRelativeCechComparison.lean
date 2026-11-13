import FaltingsOrderedRelativeRectangleComparison
import FaltingsRelativeConcentratedTermsCompatibility
import RequestProject.PNCohomology.SheafOpenSystemCore
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive

/-!
# Actual relative Čech cochains on the original rectangles

The differential is the existing alternating Čech differential. Degree q uses
only intersections of cardinality q+1; no affine or tensor comparison is
assumed at the empty intersection. The comparison is assembled from the
constructed rectangle equivalence, not from supplied relative cohomology data.
-/
noncomputable section
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.PNSerre
open scoped TensorProduct

namespace ArithCoh.Archimedean.H1BaseChange.RelativeCech

variable {R : Type} [CommRing R] {X Y : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
  (E : X.Modules)
  {ι : Type} [LinearOrder ι] (O : OpenSys X.toTopCat ι)

/-- The original curve sections with their structure-map scalar action. -/
def curveSystem : System ι R where
  M I := Γ(E, O.O I)
  grp I := inferInstance
  mod I := by
    letI := f.sectionsAlgebra (O.O I)
    exact Module.compHom _ (algebraMap R Γ(X, O.O I))
  ρ h := baseLinearSectionRestriction f E (O.anti h)
  ρ_id I x := by
    change E.presheaf.map (𝟙 (op (O.O I))) x = x
    simp
  ρ_comp h₁ h₂ x := by
    change E.presheaf.map _ (E.presheaf.map _ x) = E.presheaf.map _ x
    erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

/-- Rectangle restrictions are linear over the ring of the fixed base open,
using the original projection action, not a transported action. -/
def rectangleRestriction (V : Y.Opens) {U' U : X.Opens} (h : U' ≤ U) :
    letI : Module Γ(Y, V) Γ(RelativeRectangle.coefficient f g E,
        RelativeRectangle.rectangle f g U V) := Module.compHom _
      ((RelativeRectangle.projection f g).appLE V (RelativeRectangle.rectangle f g U V) inf_le_right).hom
    letI : Module Γ(Y, V) Γ(RelativeRectangle.coefficient f g E,
        RelativeRectangle.rectangle f g U' V) := Module.compHom _
      ((RelativeRectangle.projection f g).appLE V (RelativeRectangle.rectangle f g U' V) inf_le_right).hom
    Γ(RelativeRectangle.coefficient f g E, RelativeRectangle.rectangle f g U V) →ₗ[↑(Y.presheaf.obj (op V))]
      Γ(RelativeRectangle.coefficient f g E, RelativeRectangle.rectangle f g U' V) := by
  letI : Module Γ(Y, V) Γ(RelativeRectangle.coefficient f g E,
      RelativeRectangle.rectangle f g U V) := Module.compHom _
    ((RelativeRectangle.projection f g).appLE V (RelativeRectangle.rectangle f g U V) inf_le_right).hom
  letI : Module Γ(Y, V) Γ(RelativeRectangle.coefficient f g E,
      RelativeRectangle.rectangle f g U' V) := Module.compHom _
    ((RelativeRectangle.projection f g).appLE V (RelativeRectangle.rectangle f g U' V) inf_le_right).hom
  let k : RelativeRectangle.rectangle f g U' V ⟶ RelativeRectangle.rectangle f g U V := homOfLE (inf_le_inf ((RelativeRectangle.first f g).preimage_mono h) le_rfl)
  refine { ((RelativeRectangle.coefficient f g E).presheaf.map k.op).hom with map_smul' := ?_ }
  intro a s
  change (RelativeRectangle.coefficient f g E).presheaf.map k.op
      (((RelativeRectangle.projection f g).appLE V (RelativeRectangle.rectangle f g U V) inf_le_right a) • s) =
    ((RelativeRectangle.projection f g).appLE V (RelativeRectangle.rectangle f g U' V) inf_le_right a) •
      (RelativeRectangle.coefficient f g E).presheaf.map k.op s
  rw [Scheme.Modules.map_smul]
  exact congrArg (fun z => z.hom a •
      (RelativeRectangle.coefficient f g E).presheaf.map k.op s)
    ((RelativeRectangle.projection f g).appLE_map inf_le_right k.op)

/-- The actual rectangle section system, including its original restrictions. -/
def rectangleSystem (V : Y.Opens) : System ι Γ(Y, V) where
  M I := Γ(RelativeRectangle.coefficient f g E, RelativeRectangle.rectangle f g (O.O I) V)
  grp I := inferInstance
  mod I := Module.compHom _
    ((RelativeRectangle.projection f g).appLE V (RelativeRectangle.rectangle f g (O.O I) V) inf_le_right).hom
  ρ h := rectangleRestriction f g E V (O.anti h)
  ρ_id I x := by
    change (RelativeRectangle.coefficient f g E).presheaf.map (𝟙 _) x = x
    simp
  ρ_comp h₁ h₂ x := by
    change (RelativeRectangle.coefficient f g E).presheaf.map _
      ((RelativeRectangle.coefficient f g E).presheaf.map _ x) =
      (RelativeRectangle.coefficient f g E).presheaf.map _ x
    erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

variable [Fintype ι]
  (hO : ∀ I : Finset ι, I.Nonempty → IsAffineOpen (O.O I))
  (hE : ∀ (I : Finset ι) (hI : I.Nonempty),
    (E.restrict (hO I hI).fromSpec).IsQuasicoherent)

/-- The already constructed rectangle equivalence, with exactly the scalar
instances of the two actual section systems. -/
def intersectionTensorEquiv (V : Y.Opens) (hV : IsAffineOpen V)
    (I : Finset ι) (hI : I.Nonempty) :
    letI := g.sectionsAlgebra V
    Γ(Y,V) ⊗[R] (curveSystem f E O).M I ≃ₗ[Γ(Y,V)]
      (rectangleSystem f g E O V).M I := by
  letI := g.sectionsAlgebra V
  haveI := hE I hI
  exact RelativeRectangle.tensorModuleEquiv f g E (O.O I) (hO I hI) V hV

/-- Positive-degree Čech terms are scalar extensions of the original curve
terms. The empty intersection is deliberately outside this equivalence. -/
def cochainTensorEquiv (V : Y.Opens) (hV : IsAffineOpen V) (q : ℕ) :
    letI := g.sectionsAlgebra V
    Γ(Y, V) ⊗[R] concentratedCochains (curveSystem f E O) (q+1) ≃ₗ[Γ(Y, V)]
      concentratedCochains (rectangleSystem f g E O V) (q+1) := by
  letI := g.sectionsAlgebra V
  let Iq := {I : Finset ι // I.card = q+1}
  let eI (I : Iq) : Γ(Y, V) ⊗[R] (curveSystem f E O).M I.val ≃ₗ[Γ(Y, V)]
      (rectangleSystem f g E O V).M I.val := by
    exact intersectionTensorEquiv f g E O hO hE V hV I.val
      (Finset.card_pos.mp (by omega))
  exact ((concentratedCochainsEquiv (curveSystem f E O) (q+1)).baseChange R Γ(Y,V) _ _).trans
    ((TensorProduct.piRight R Γ(Y,V) Γ(Y,V) (fun I : Iq => (curveSystem f E O).M I.val)).trans
      ((LinearEquiv.piCongrRight eI).trans
        (concentratedCochainsEquiv (rectangleSystem f g E O V) (q+1)).symm))

/-- On every genuine Čech intersection, the degree comparison is precisely
the original rectangle comparison, not an arbitrary linear equivalence. -/
theorem cochainTensorEquiv_tmul_apply (V : Y.Opens) (hV : IsAffineOpen V) (q : ℕ)
    (a : Γ(Y,V)) (c : concentratedCochains (curveSystem f E O) (q+1))
    (I : Finset ι) (hI : I.card = q+1) :
    letI := g.sectionsAlgebra V
    (cochainTensorEquiv f g E O hO hE V hV q (a ⊗ₜ[R] c)).val I =
      intersectionTensorEquiv f g E O hO hE V hV I
        (Finset.card_pos.mp (by omega)) (a ⊗ₜ[R] c.val I) := by
  letI := g.sectionsAlgebra V
  change (if h : I.card = q+1 then
    intersectionTensorEquiv f g E O hO hE V hV I
      (Finset.card_pos.mp (by omega)) (a ⊗ₜ[R] c.val I) else 0) = _
  rw [dif_pos hI]

omit [Fintype ι] in
/-- The component equivalences commute with the actual restrictions appearing
in the Čech differential. -/
theorem intersectionTensorEquiv_restrict (V : Y.Opens) (hV : IsAffineOpen V)
    {I J : Finset ι} (hI : I.Nonempty) (hJ : J.Nonempty) (h : I ⊆ J) :
    letI := g.sectionsAlgebra V
    ∀ t : Γ(Y,V) ⊗[R] (curveSystem f E O).M I,
      (rectangleSystem f g E O V).ρ h
          (intersectionTensorEquiv f g E O hO hE V hV I hI t) =
        intersectionTensorEquiv f g E O hO hE V hV J hJ
          (((curveSystem f E O).ρ h).baseChange Γ(Y,V) t) := by
  letI := g.sectionsAlgebra V
  haveI := hE I hI
  haveI := hE J hJ
  exact RelativeRectangle.tensorModuleEquiv_restrict_curve f g E
    (O.anti h) (hO I hI) (hO J hJ) V hV

/-- The actual alternating differential commutes with the degreewise tensor
comparison. This is chain-level compatibility, not only a cohomology identity. -/
theorem cochainTensorEquiv_d (V : Y.Opens) (hV : IsAffineOpen V) (q : ℕ) :
    letI := g.sectionsAlgebra V
    ∀ t : Γ(Y,V) ⊗[R] concentratedCochains (curveSystem f E O) (q+1),
      cochainTensorEquiv f g E O hO hE V hV (q+1)
          ((concentratedDifferential (curveSystem f E O) (q+1)).baseChange Γ(Y,V) t) =
        concentratedDifferential (rectangleSystem f g E O V) (q+1)
          (cochainTensorEquiv f g E O hO hE V hV q t) := by
  letI := g.sectionsAlgebra V
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    apply Subtype.ext
    funext J
    by_cases hJ : J.card = (q+1)+1
    · rw [LinearMap.baseChange_tmul,
        cochainTensorEquiv_tmul_apply f g E O hO hE V hV (q+1) a
          (concentratedDifferential (curveSystem f E O) (q+1) c) J hJ]
      change intersectionTensorEquiv f g E O hO hE V hV J _
          (a ⊗ₜ[R] ((curveSystem f E O).d c.val J)) =
        (rectangleSystem f g E O V).d
          (cochainTensorEquiv f g E O hO hE V hV q (a ⊗ₜ[R] c)).val J
      simp only [System.d_apply, TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [TensorProduct.tmul_smul, map_zsmul]
      have hcard : (J.erase i).card = q+1 := by
        rw [Finset.card_erase_of_mem hi, hJ]
        omega
      rw [cochainTensorEquiv_tmul_apply f g E O hO hE V hV q a c (J.erase i) hcard]
      congr 1
      exact (intersectionTensorEquiv_restrict f g E O hO hE V hV
        (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
        (Finset.erase_subset i J) (a ⊗ₜ[R] c.val (J.erase i))).symm
    · exact (cochainTensorEquiv f g E O hO hE V hV (q+1) _).property J hJ |>.trans
        ((concentratedDifferential (rectangleSystem f g E O V) (q+1) _).property J hJ).symm

/-- A genuine chain isomorphism from the standard extension-of-scalars functor
applied to the original curve Čech complex, to the actual rectangle complex. -/
def cechComplexIso (V : Y.Opens) (hV : IsAffineOpen V) :
    letI := g.sectionsAlgebra V
    ((ModuleCat.extendScalars (algebraMap R Γ(Y,V))).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (systemCechComplex (curveSystem f E O)) ≅
      systemCechComplex (rectangleSystem f g E O V) := by
  letI := g.sectionsAlgebra V
  refine HomologicalComplex.Hom.isoOfComponents
    (fun q => (cochainTensorEquiv f g E O hO hE V hV q).toModuleIso) ?_
  intro i j hij
  have hj : i+1 = j := hij
  subst j
  simp only [Functor.mapHomologicalComplex_obj_d, systemCechComplex, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact (cochainTensorEquiv_d f g E O hO hE V hV i t).symm

end ArithCoh.Archimedean.H1BaseChange.RelativeCech
