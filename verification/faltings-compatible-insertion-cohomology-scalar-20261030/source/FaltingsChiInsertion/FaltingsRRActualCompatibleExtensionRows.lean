import FaltingsChiInsertion.FaltingsOriginalInsertionLiftContraction
import FaltingsChiInsertion.FaltingsImageInsertionDensity

/-! CHECKED COMPONENT SOURCE. The actual compatible middle differential
is d.coprod e. Its four cohomology arrows and three image rows below are
computed from that SAME block. Both degree-one terms are full cokernels.
No cohomology splitting or determinant square is a hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.InsertionMaps ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension

/- These two retained row constructions use only the module structure.
Writing ker/range explicitly avoids requesting an inner product on the
ordinary product V × Q. No norm, isometry, or differential is changed. -/
section AlgebraicDifferentialRows
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/- The same differential's kernel/image and image/cokernel rows. -/
def sourceRow (d : X →ₗ[ℂ] Y) :
    ExactRow ℂ (LinearMap.ker d) X (LinearMap.range d) where
  i := (LinearMap.ker d).subtype
  q := d.rangeRestrict
  injective := Subtype.val_injective
  surjective := d.surjective_rangeRestrict
  exact := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext x.property

def targetRow (d : X →ₗ[ℂ] Y) :
    ExactRow ℂ (LinearMap.range d) Y (Y ⧸ LinearMap.range d) where
  i := (LinearMap.range d).subtype
  q := (LinearMap.range d).mkQ
  injective := Subtype.val_injective
  surjective := (LinearMap.range d).mkQ_surjective
  exact := by
    intro w
    constructor
    · intro hw
      exact ⟨⟨w, (Submodule.Quotient.mk_eq_zero _).mp hw⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr w.property

end AlgebraicDifferentialRows


variable {V W Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
  (d : V →ₗ[ℂ] W) (e : Q →ₗ[ℂ] W)

abbrev middleDifferential : (V × Q) →ₗ[ℂ] W := d.coprod e
abbrev leftH1 := W ⧸ LinearMap.range d
abbrev middleH1 := W ⧸ LinearMap.range (middleDifferential d e)

def f : LinearMap.ker d →ₗ[ℂ] LinearMap.ker (middleDifferential d e) :=
  ((LinearMap.inl ℂ V Q).comp (LinearMap.ker d).subtype).codRestrict _ (by
    intro x
    change d x + e 0 = 0
    rw [x.property, map_zero, add_zero])
def q : LinearMap.ker (middleDifferential d e) →ₗ[ℂ] Q :=
  (LinearMap.snd ℂ V Q).comp (LinearMap.ker (middleDifferential d e)).subtype

def delta : Q →ₗ[ℂ] leftH1 d := (LinearMap.range d).mkQ.comp e

def h : leftH1 d →ₗ[ℂ] middleH1 d e :=
  (LinearMap.range d).liftQ (LinearMap.range (middleDifferential d e)).mkQ (by
    rintro _ ⟨x, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨(x, 0), by simp [middleDifferential]⟩)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Q] in
@[simp] theorem h_mk (w : W) : h d e (Submodule.Quotient.mk w) =
    (Submodule.Quotient.mk w : middleH1 d e) := rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Q] in
 theorem f_injective : Function.Injective (f d e) := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : LinearMap.ker (middleDifferential d e) => x.val.1) hab

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Q] in
 theorem f_q_exact : Function.Exact (f d e) (q d e) := by
  intro x
  constructor
  · intro hx
    have hz : d x.val.1 = 0 := by
      have hh := x.property
      change d x.val.1 + e x.val.2 = 0 at hh
      change x.val.2 = 0 at hx
      simpa only [hx, map_zero, add_zero] using hh
    refine ⟨⟨x.val.1, hz⟩, ?_⟩
    apply Subtype.ext
    change (x.val.1, 0) = x.val
    exact Prod.ext rfl hx.symm
  · rintro ⟨a, rfl⟩
    rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Q] in
 theorem q_delta_exact : Function.Exact (q d e) (delta d e) := by
  intro z
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    refine ⟨⟨(-v, z), ?_⟩, rfl⟩
    change d (-v) + e z = 0
    rw [map_neg, hv, neg_add_cancel]
  · rintro ⟨x, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨-x.val.1, ?_⟩
    have hx := x.property
    change d x.val.1 + e x.val.2 = 0 at hx
    change d (-x.val.1) = e x.val.2
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right hx

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Q] in
 theorem delta_h_exact : Function.Exact (delta d e) (h d e) := by
  intro z
  obtain ⟨w, rfl⟩ := (LinearMap.range d).mkQ_surjective z
  constructor
  · intro hw
    obtain ⟨⟨v, x⟩, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw
    refine ⟨x, ?_⟩
    change (Submodule.Quotient.mk (e x) : leftH1 d) = Submodule.Quotient.mk w
    rw [← hx]
    change (LinearMap.range d).mkQ (e x) =
      (LinearMap.range d).mkQ (d v + e x)
    rw [map_add, show (LinearMap.range d).mkQ (d v) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩, zero_add]
  · rintro ⟨x, hx⟩
    rw [← hx]
    change (Submodule.Quotient.mk (e x) : middleH1 d e) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨(0, x), by simp [middleDifferential]⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Q] in
 theorem h_surjective : Function.Surjective (h d e) := by
  intro z
  obtain ⟨w, rfl⟩ := (LinearMap.range (middleDifferential d e)).mkQ_surjective z
  exact ⟨(LinearMap.range d).mkQ w, rfl⟩

abbrev firstRow := firstImageRow (f d e) (q d e) (f_injective d e) (f_q_exact d e)
abbrev middleRow := middleImageRow (q d e) (delta d e) (q_delta_exact d e)
abbrev lastRow := lastImageRow (delta d e) (h d e) (delta_h_exact d e) (h_surjective d e)
abbrev U := LinearMap.range (q d e)
abbrev J := LinearMap.range (delta d e)

/- The target of the required comparison is the EXISTING image insertion,
not an equivalence selected by a determinant scalar. -/
def insertion :
    (CohomologyLine (LinearMap.ker d) (leftH1 d) ⊗[ℂ] TopExterior Q) ≃ₗ[ℂ]
      CohomologyLine (LinearMap.ker (middleDifferential d e)) (middleH1 d e) :=
  imageFiveTermInsertion (f d e) (q d e) (delta d e) (h d e)
    (f_injective d e) (f_q_exact d e) (q_delta_exact d e)
    (delta_h_exact d e) (h_surjective d e)

/- The actual boundary space is the old boundaries followed by the
connecting-image lifts, without throwing away the extension block. -/
def boundaryMap : LinearMap.range d × J d e →ₗ[ℂ] LinearMap.range (middleDifferential d e) :=
  (((LinearMap.range d).subtype).coprod (e.comp (middleRow d e).chooseSection.val)).codRestrict _ (by
    rintro ⟨b, j⟩
    refine ⟨((sourceRow d).chooseSection.val b, (middleRow d e).chooseSection.val j), ?_⟩
    change d ((sourceRow d).chooseSection.val b) + e _ = b.val + e _
    congr 1
    exact congrArg Subtype.val (LinearMap.congr_fun (sourceRow d).chooseSection.property b))

omit [FiniteDimensional ℂ W] in
 theorem boundaryMap_bijective : Function.Bijective (boundaryMap d e) := by
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    rintro ⟨b, j⟩ hz
    have hh := congrArg (fun w : LinearMap.range (middleDifferential d e) => (LinearMap.range d).mkQ w.val) hz
    have hj : j = 0 := by
      apply Subtype.ext
      have hv := congrArg Subtype.val
        (LinearMap.congr_fun (middleRow d e).chooseSection.property j)
      change (LinearMap.range d).mkQ (b.val + e ((middleRow d e).chooseSection.val j)) = 0 at hh
      have hb0 : (LinearMap.range d).mkQ b.val = 0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mpr b.property
      rw [map_add, hb0, zero_add] at hh
      exact hv.symm.trans hh
    subst j
    have hb : b = 0 := by
      apply Subtype.ext
      simpa only [boundaryMap, LinearMap.codRestrict_apply, LinearMap.coprod_apply,
        LinearMap.comp_apply, map_zero, add_zero, Submodule.coe_zero] using
        congrArg Subtype.val hz
    exact Prod.ext hb rfl
  · intro x
    obtain ⟨⟨v, z⟩, hvz⟩ := x.property
    let j : J d e := (delta d e).rangeRestrict z
    let b : LinearMap.range d := ⟨x.val - e ((middleRow d e).chooseSection.val j), by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (LinearMap.range d).mkQ (x.val - e ((middleRow d e).chooseSection.val j)) = 0
      have hj := congrArg Subtype.val
        (LinearMap.congr_fun (middleRow d e).chooseSection.property j)
      have hdv : (LinearMap.range d).mkQ (d v) = 0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mpr ⟨v, rfl⟩
      rw [map_sub, sub_eq_zero, ← hvz]
      change (LinearMap.range d).mkQ (d v + e z) =
        (LinearMap.range d).mkQ (e ((middleRow d e).chooseSection.val j))
      rw [map_add, hdv, zero_add]
      exact hj.symm⟩
    refine ⟨(b, j), ?_⟩
    apply Subtype.ext
    exact sub_add_cancel _ _

def boundaryEquiv : (LinearMap.range d × J d e) ≃ₗ[ℂ] LinearMap.range (middleDifferential d e) :=
  LinearEquiv.ofBijective (boundaryMap d e) (boundaryMap_bijective d e)

/- Source lifts of the middle boundaries retain exactly the original
quotient-image lift, rather than a different cohomology representative. -/
def middleBoundarySection : (sourceRow (middleDifferential d e)).Section :=
  ⟨(((sourceRow d).chooseSection.val).prodMap
      (middleRow d e).chooseSection.val).comp (boundaryEquiv d e).symm.toLinearMap, by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    let z := (boundaryEquiv d e).symm b
    have hs : d ((sourceRow d).chooseSection.val z.1) = z.1.val :=
      congrArg Subtype.val
        (LinearMap.congr_fun (sourceRow d).chooseSection.property z.1)
    have hb := congrArg Subtype.val ((boundaryEquiv d e).apply_symm_apply b)
    change z.1.val + e ((middleRow d e).chooseSection.val z.2) = b.val at hb
    change d ((sourceRow d).chooseSection.val z.1) +
      e ((middleRow d e).chooseSection.val z.2) = b.val
    rw [hs]
    exact hb⟩

/- Full middle H1 lifts go through the actual last image row and the
original full-H1 quotient section. -/
def middleCokernelSection : (targetRow (middleDifferential d e)).Section :=
  ⟨(targetRow d).chooseSection.val.comp (lastRow d e).chooseSection.val, by
    apply LinearMap.ext
    intro z
    have ht := LinearMap.congr_fun (targetRow d).chooseSection.property
      ((lastRow d e).chooseSection.val z)
    have hl := LinearMap.congr_fun (lastRow d e).chooseSection.property z
    have hh := congrArg (h d e) ht
    exact hh.trans hl⟩

end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
