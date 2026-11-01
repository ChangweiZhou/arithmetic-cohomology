import RequestProject.Archimedean.CartierPointKernelEvaluation
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! The original point ideal is exactly the kernel of the actual affine section
evaluator. This supplies the algebraic hypothesis of the proved simple-zero
producer, rather than assuming a nonzero analytic derivative. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean

theorem affinePointSectionHom_ker_eq_originalIdeal
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (U : X.affineOpens) (q : AffineSchemePoint f U.1) :
    RingHom.ker (affinePointSectionHom U.2 q.val).hom =
      (q.val ≫ U.1.ι).ker.ideal U := by
  let p := q.val ≫ U.1.ι
  letI : QuasiCompact p := ⟨fun V _ _ => (Set.toFinite (p ⁻¹' V)).isCompact⟩
  have hp : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ p ⁻¹ᵁ U.1 := by
    intro x hx
    exact (q.val x).property
  have hpre : p ⁻¹ᵁ U.1 = ⊤ := top_unique hp
  have htop : U.1.topIso.inv = U.1.ι.appLE U.1 ⊤ (by
      intro x hx
      exact x.property) := by
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
    rfl
  have hcomp : U.1.topIso.inv ≫ q.val.appTop = p.appLE U.1 ⊤ hp := by
    rw [htop]
    dsimp only [Scheme.Hom.appTop]
    rw [q.val.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rfl
  have hγ : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom :=
    (ConcreteCategory.bijective_of_isIso _).injective
  have hres : Function.Injective
      ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE hp).op) := by
    change Function.Injective ((Spec (CommRingCat.of ℂ)).presheaf.map (eqToHom hpre.symm).op)
    exact (ConcreteCategory.bijective_of_isIso _).injective
  rw [affinePointSectionHom_eq_appTop, ← Category.assoc, hcomp]
  change RingHom.ker ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp
    (p.appLE U.1 ⊤ hp).hom) = p.ker.ideal U
  rw [RingHom.ker_comp_of_injective _ hγ, Scheme.Hom.ker_apply]
  change RingHom.ker (((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE hp).op).hom.comp
    (p.app U.1).hom) = RingHom.ker (p.app U.1).hom
  exact RingHom.ker_comp_of_injective _ hres

end ArithCoh.Archimedean
