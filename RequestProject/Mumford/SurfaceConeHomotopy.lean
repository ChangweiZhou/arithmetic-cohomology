module

public import RequestProject.Mumford.SurfaceAcyclicConeDeterminant
public import RequestProject.DRR.InsertionMaps.Naturality
public import RequestProject.SerreLambda.IntegralDeterminantComposition

/-! Actual chain homotopies give determinant-one shears of the genuine four-term surface cones. -/

@[expose] public section
noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct

namespace ArithCoh.Mumford.SurfaceConeHomotopy
open SerreLambda DRR DRR.InsertionMaps SurfaceFiniteModel SurfaceFiniteCochain
  SurfaceAcyclicConeDeterminant

universe u
variable {R : Type u} [CommRing R]
  {P0 P1 P2 Q0 Q1 Q2 : Type u}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P2] [Module R P2] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1] [AddCommGroup Q2] [Module R Q2]
  {p0 : P0 →ₗ[R] P1} {p1 : P1 →ₗ[R] P2}
  {q0 : Q0 →ₗ[R] Q1} {q1 : Q1 →ₗ[R] Q2}
  {f g : ThreeTermHom p0 p1 q0 q1}

/-- An actual three-term chain homotopy, with both degree-lowering maps retained. -/
structure ThreeTermHomotopy (f g : ThreeTermHom p0 p1 q0 q1) where
  h10 : P1 →ₗ[R] Q0
  h21 : P2 →ₗ[R] Q1
  comm0 : f.f0 - g.f0 = h10 ∘ₗ p0
  comm1 : f.f1 - g.f1 = q0 ∘ₗ h10 + h21 ∘ₗ p1
  comm2 : f.f2 - g.f2 = q1 ∘ₗ h21

namespace ThreeTermHomotopy
variable (H : ThreeTermHomotopy f g)

@[simp] theorem comm0_apply (x : P0) : f.f0 x - g.f0 x = H.h10 (p0 x) :=
  LinearMap.congr_fun H.comm0 x
@[simp] theorem comm1_apply (x : P1) :
    f.f1 x - g.f1 x = q0 (H.h10 x) + H.h21 (p1 x) := LinearMap.congr_fun H.comm1 x
@[simp] theorem comm2_apply (x : P2) : f.f2 x - g.f2 x = q1 (H.h21 x) :=
  LinearMap.congr_fun H.comm2 x

/-- Reversing the original homotopy reverses both actual shears. -/
def symm : ThreeTermHomotopy g f where
  h10 := -H.h10
  h21 := -H.h21
  comm0 := by rw [← neg_sub, H.comm0, LinearMap.neg_comp]
  comm1 := by rw [← neg_sub, H.comm1, LinearMap.comp_neg, LinearMap.neg_comp, neg_add]
  comm2 := by rw [← neg_sub, H.comm2, LinearMap.comp_neg]

/-- The concrete homotopy is extracted from a genuine categorical cochain homotopy. -/
def ofCochainHomotopy (hp : p1 ∘ₗ p0 = 0) (hq : q1 ∘ₗ q0 = 0)
    (H : Homotopy (threeTermCochainMap hp hq f) (threeTermCochainMap hp hq g)) :
    ThreeTermHomotopy f g := by
  let h10 : P1 →ₗ[R] Q0 := (H.hom 1 0).hom
  let h21 : P2 →ₗ[R] Q1 := (H.hom 2 1).hom
  refine ⟨h10,h21,?_,?_,?_⟩
  · have hh := H.comm 0
    rw [dNext_eq H.hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      prevD_eq_zero H.hom 0 (by decide), threeTermCochain_d_zero] at hh
    have h := congrArg (fun k => k.hom) hh
    change f.f0 = h10 ∘ₗ p0 + 0 + g.f0 at h
    simpa only [add_zero] using (sub_eq_iff_eq_add).mpr h
  · have hh := H.comm 1
    rw [dNext_eq H.hom (show (ComplexShape.up ℕ).Rel 1 2 from rfl),
      prevD_eq H.hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      threeTermCochain_d_one, threeTermCochain_d_zero] at hh
    have h := congrArg (fun k => k.hom) hh
    change f.f1 = h21 ∘ₗ p1 + q0 ∘ₗ h10 + g.f1 at h
    simpa only [add_comm] using (sub_eq_iff_eq_add).mpr h
  · have hh := H.comm 2
    have hd2 : (threeTermCochain p0 p1 hp).d 2 3 = 0 := by
      simp [threeTermCochain, CochainComplex.of, threeTermDifferential]
    rw [dNext_eq H.hom (show (ComplexShape.up ℕ).Rel 2 3 from rfl),
      prevD_eq H.hom (show (ComplexShape.up ℕ).Rel 1 2 from rfl), hd2,
      threeTermCochain_d_one, CategoryTheory.Limits.zero_comp] at hh
    have h := congrArg (fun k => k.hom) hh
    change f.f2 = 0 + q1 ∘ₗ h21 + g.f2 at h
    simpa only [zero_add] using (sub_eq_iff_eq_add).mpr h

end ThreeTermHomotopy

variable (H : ThreeTermHomotopy f g)

/-- Actual change of cone degree zero. -/
def coneShear0 : (Q0 × P1) ≃ₗ[R] Q0 × P1 := upperShear H.h10

/-- Actual change of cone degree one. -/
def coneShear1 : (Q1 × P2) ≃ₗ[R] Q1 × P2 := upperShear H.h21

/-- The first actual cone square commutes, with its original minus differential. -/
theorem coneShear_first (x : P0) : coneShear0 H (coneFirst f x) = coneFirst g x := by
  apply Prod.ext
  · change f.f0 x + H.h10 (-p0 x) = g.f0 x
    rw [map_neg, ← H.comm0_apply]
    abel
  · rfl

/-- Both homotopy terms are required for the actual middle cone square. -/
theorem coneShear_middle (z : Q0 × P1) :
    coneMiddle g (coneShear0 H z) = coneShear1 H (coneMiddle f z) := by
  apply Prod.ext
  · change q0 (z.1 + H.h10 z.2) + g.f1 z.2 =
      (q0 z.1 + f.f1 z.2) + H.h21 (-p1 z.2)
    rw [map_add, map_neg]
    have hh : q0 (H.h10 z.2) = f.f1 z.2 - g.f1 z.2 - H.h21 (p1 z.2) := by
      rw [H.comm1_apply]
      abel
    rw [hh]
    abel
  · rfl

/-- The final actual cone square retains the original H2 component. -/
theorem coneShear_last (z : Q1 × P2) : coneLast g (coneShear1 H z) = coneLast f z := by
  change q1 (z.1 + H.h21 z.2) + g.f2 z.2 = q1 z.1 + f.f2 z.2
  rw [map_add, ← H.comm2_apply]
  abel

/-- The actual shear carries the original cone cycle module onto the new one. -/
theorem coneShear_cycles : (coneCycles f).map (coneShear1 H).toLinearMap = coneCycles g := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change coneLast g (coneShear1 H x) = 0
    rw [coneShear_last]
    exact hx
  · intro hz
    refine ⟨(coneShear1 H).symm z, ?_, LinearEquiv.apply_symm_apply _ _⟩
    have hh := coneShear_last H ((coneShear1 H).symm z)
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh.symm.trans hz

/-- The auxiliary cycle-module equivalence is the restriction of the genuine degree-one shear. -/
def coneCycleEquiv : coneCycles f ≃ₗ[R] coneCycles g :=
  (coneShear1 H).ofSubmodules _ _ (coneShear_cycles H)

@[simp] theorem coneCycleEquiv_apply (x : coneCycles f) :
    (coneCycleEquiv H x : Q1 × P2) = coneShear1 H x := rfl

variable (hp : p1 ∘ₗ p0 = 0) (hq : q1 ∘ₗ q0 = 0)
  (hf01 : IsQuasiIso (f.cyclesHom hp hq)) (hf2 : Function.Bijective f.H2map)
  (hg01 : IsQuasiIso (g.cyclesHom hp hq)) (hg2 : Function.Bijective g.H2map)

/-- The first exact-row injection square comes from the original homotopy. -/
theorem coneLeftRow_injection :
    (coneShear0 H).toLinearMap ∘ₗ (coneLeftRow hp hq f hf01 hf2).i =
      (coneLeftRow hp hq g hg01 hg2).i ∘ₗ (LinearEquiv.refl R P0).toLinearMap := by
  apply LinearMap.ext
  exact coneShear_first H

/-- The first exact-row quotient square uses the actual restricted shear. -/
theorem coneLeftRow_quotient :
    (coneLeftRow hp hq g hg01 hg2).q ∘ₗ (coneShear0 H).toLinearMap =
      (coneCycleEquiv H).toLinearMap ∘ₗ (coneLeftRow hp hq f hf01 hf2).q := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact coneShear_middle H z

/-- The second exact-row injection square is literal restriction of the degree-one map. -/
theorem coneRightRow_injection :
    (coneShear1 H).toLinearMap ∘ₗ (coneRightRow f hf2).i =
      (coneRightRow g hg2).i ∘ₗ (coneCycleEquiv H).toLinearMap := rfl

/-- The final exact-row quotient square is the actual degree-two homotopy identity. -/
theorem coneRightRow_quotient :
    (coneRightRow g hg2).q ∘ₗ (coneShear1 H).toLinearMap =
      (LinearEquiv.refl R Q2).toLinearMap ∘ₗ (coneRightRow f hf2).q := by
  apply LinearMap.ext
  exact coneShear_last H

section Scalar
variable {K : Type u} [Field K] [Algebra R K]
  (a1 : IntegralDeterminantData R K P1) (a2 : IntegralDeterminantData R K P2)
  (b0 : IntegralDeterminantData R K Q0) (b1 : IntegralDeterminantData R K Q1)

/-- The actual degree-zero cone change has determinant one in the original product coordinates. -/
theorem coneShear0_determinant :
    determinantScalar (finProdBasis b0.basis a1.basis) (finProdBasis b0.basis a1.basis)
      (genericProdEquiv (K := K) (coneShear0 H)) = 1 := by
  rw [coneShear0, genericProdEquiv_upperShear, finProdBasis,
    determinantScalar_reindex, determinantScalar_upperShear]

/-- The actual degree-one cone change also has determinant one, including the final source term. -/
theorem coneShear1_determinant :
    determinantScalar (finProdBasis b1.basis a2.basis) (finProdBasis b1.basis a2.basis)
      (genericProdEquiv (K := K) (coneShear1 H)) = 1 := by
  rw [coneShear1, genericProdEquiv_upperShear, finProdBasis,
    determinantScalar_reindex, determinantScalar_upperShear]

end Scalar
end ArithCoh.Mumford.SurfaceConeHomotopy
