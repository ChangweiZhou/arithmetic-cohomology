import RequestProject.Archimedean.CartierPointSectionEvaluation

/-! Actual vanishing of an original point-ideal section under the independently
constructed affine evaluator. No analytic zero is assumed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean

/-- Evaluate an actual section of the kernel ideal at its original point. -/
theorem sectionEvaluation_mem_point_kernel
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (U : X.affineOpens) (q : AffineSchemePoint f U.1)
    (t : Γ(X, U.1)) (ht : t ∈ (q.val ≫ U.1.ι).ker.ideal U) :
    AffineSchemePoint.sectionEvaluation f q t = 0 := by
  let p := q.val ≫ U.1.ι
  have hp : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ p ⁻¹ᵁ U.1 := by
    intro x hx
    exact (q.val x).property
  have hzero : p.app U.1 t = 0 :=
    RingHom.mem_ker.mp (p.ideal_ker_le U ht)
  have hzero' : p.appLE U.1 ⊤ hp t = 0 := by
    change ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE hp).op) (p.app U.1 t) = 0
    rw [hzero, map_zero]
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
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    ((U.1.topIso.inv ≫ q.val.appTop) t) = 0
  rw [hcomp, hzero', map_zero]

/-- A literal regular equation of the original point ideal vanishes there. -/
theorem sectionEvaluation_point_equation_zero
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (U : X.affineOpens) (q : AffineSchemePoint f U.1)
    (t : Γ(X, U.1)) (hI : (q.val ≫ U.1.ι).ker.ideal U = Ideal.span {t}) :
    AffineSchemePoint.sectionEvaluation f q t = 0 := by
  apply sectionEvaluation_mem_point_kernel f U q t
  rw [hI]
  exact Ideal.subset_span (Set.mem_singleton t)

end ArithCoh.Archimedean
