import ActualGlobalRealified
import ActualArchGlobalLocalization

/-!
# The genuine whole-field NON-realified arithmetic endpoint

III3.7(i)-(ii),3.10(i),(iii),3.11(i)(c),(ii)(c); I Example3.5(i).
This is the actual arithmetic model on integral finite divisors, real metrics,
and the WHOLE native number-field unit group. It retains the rational function
before realification. All actual native finite/arch realified localizations
are constructed by composition with its actual realification functor.
No MOD/mod identification, all-log compatibility, region or q comparison is
assumed. The two source realizations must subsequently be bound separately.
-/
noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesArithmetic
open CategoryTheory NumberField Iut.Frobenioid Iut.Arakelov
open Iut.Frobenioid.ArithLineBundle'
variable (F : Type u) [Field F] [NumberField F]

/-- Integral finite orders and actual archimedean metrics. -/
abbrev Divisors := (FinitePlace F →₀ ℤ) × (InfinitePlace F → ℝ)

def effective : AddSubmonoid (Divisors F) where
  carrier := {x | (∀ w, 0 ≤ x.1 w) ∧ ∀ v, 0 ≤ x.2 v}
  zero_mem' := ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  add_mem' hx hy := ⟨fun w => add_nonneg (hx.1 w) (hy.1 w),
    fun v => add_nonneg (hx.2 v) (hy.2 v)⟩

theorem effective_sharp {x : Divisors F} (h : x ∈ effective F)
    (h' : -x ∈ effective F) : x = 0 := by
  apply Prod.ext
  · apply Finsupp.ext; intro w
    have hn := h'.1 w
    simp only [Prod.fst_neg,Finsupp.coe_neg,Pi.neg_apply,Left.nonneg_neg_iff] at hn
    exact le_antisymm hn (h.1 w)
  · funext v
    have hn := h'.2 v
    simp only [Prod.snd_neg,Pi.neg_apply,Left.nonneg_neg_iff] at hn
    exact le_antisymm hn (h.2 v)

theorem effective_saturated {x : Divisors F} (n : ℕ) (hn : 0 < n)
    (h : n • x ∈ effective F) : x ∈ effective F := by
  constructor
  · intro w
    have hw := h.1 w
    simp only [Prod.smul_fst,Finsupp.coe_smul,Pi.smul_apply,nsmul_eq_mul] at hw
    exact nonneg_of_mul_nonneg_right hw (by exact_mod_cast hn : (0 : ℤ) < n)
  · intro v
    have hv := h.2 v
    simp only [Prod.smul_snd,Pi.smul_apply,nsmul_eq_mul] at hv
    exact nonneg_of_mul_nonneg_right hv (by exact_mod_cast hn : (0 : ℝ) < n)

theorem effective_generating (x : Divisors F) :
    ∃ a ∈ effective F, ∃ b ∈ effective F, x = a-b := by
  let a : Divisors F := (x.1.mapRange (fun t => max t 0) (by simp),fun v => max (x.2 v) 0)
  let b : Divisors F := (x.1.mapRange (fun t => max (-t) 0) (by simp),fun v => max (-x.2 v) 0)
  refine ⟨a,⟨fun w => by simp [a],fun v => by simp [a]⟩,
    b,⟨fun w => by simp [b],fun v => by simp [b]⟩,?_⟩
  apply Prod.ext
  · apply Finsupp.ext; intro w
    simp only [a,b,Prod.fst_sub,Finsupp.coe_sub,Pi.sub_apply,Finsupp.mapRange_apply]
    exact (max_zero_sub_max_neg_zero_eq_self (x.1 w)).symm
  · funext v
    exact (max_zero_sub_max_neg_zero_eq_self (x.2 v)).symm

/-- The actual inclusion into real arithmetic divisors. -/
def realDivisor : Divisors F →+ ArithDiv F where
  toFun x := (x.1.mapRange (fun z : ℤ => (z : ℝ)) (by simp),x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem realDivisor_injective : Function.Injective (realDivisor F) := by
  intro x y h
  apply Prod.ext
  · apply Finsupp.ext; intro w
    have hw := congrArg (fun z : ArithDiv F => z.1 w) h
    change (x.1 w : ℝ) = y.1 w at hw
    exact_mod_cast hw
  · exact congrArg (fun z : ArithDiv F => z.2) h

/-- Actual arithmetic divisor of an arithmetic line bundle, retaining integer orders. -/
def bundleDivisor (L : ArithLineBundle F) : Divisors F :=
  (Finsupp.ofSupportFinite L.ord L.finite_support_ord,fun v => -Real.log (L.inf v))

@[simp] theorem realDivisor_bundle (L : ArithLineBundle F) :
    realDivisor F (bundleDivisor F L) = toDiv L := by
  apply Prod.ext
  · apply Finsupp.ext; intro w; rfl
  · rfl

/-- Native rational functions are the WHOLE actual F×, not their divisor image. -/
def principalDivisor : Additive Fˣ →+ Divisors F where
  toFun x := bundleDivisor F (ArithLineBundle.principal (x.toMul : F) x.toMul.ne_zero)
  map_zero' := by
    apply realDivisor_injective F
    change realDivisor F (bundleDivisor F (ArithLineBundle.principal (1 : F) one_ne_zero)) =
      realDivisor F 0
    rw [realDivisor_bundle,(realDivisor F).map_zero]
    apply Prod.ext
    · apply Finsupp.ext; intro w
      simp [toDiv,ArithLineBundle.ord,ArithLineBundle.principal]
      rfl
    · funext w
      simp [toDiv,ArithLineBundle.principal]
  map_add' x y := by
    apply realDivisor_injective F
    change realDivisor F (bundleDivisor F
        (ArithLineBundle.principal ((x.toMul : F)*(y.toMul : F))
          (mul_ne_zero x.toMul.ne_zero y.toMul.ne_zero))) =
      realDivisor F (bundleDivisor F (ArithLineBundle.principal (x.toMul : F) x.toMul.ne_zero) +
        bundleDivisor F (ArithLineBundle.principal (y.toMul : F) y.toMul.ne_zero))
    rw [(realDivisor F).map_add,realDivisor_bundle,realDivisor_bundle,realDivisor_bundle]
    have hc : toDiv (ArithLineBundle.principal ((x.toMul : F)*(y.toMul : F))
        (mul_ne_zero x.toMul.ne_zero y.toMul.ne_zero)) =
        toDiv ((ArithLineBundle.principal (x.toMul : F) x.toMul.ne_zero).mul
          (ArithLineBundle.principal (y.toMul : F) y.toMul.ne_zero)) := by
      apply toDiv_congr
      · intro w; simp [ArithLineBundle.principal,ArithLineBundle.mul]
      · intro w; exact map_mul w _ _
    exact hc.trans (toDiv_mul _ _)

abbrev phi : DivMonoid.{u} Pt := constDivMonoid (Divisors F) (effective F)
  (effective_sharp F) (effective_saturated F) (effective_generating F)
abbrev functions : GrpOn.{u} Pt := constGrpOn (Additive Fˣ)
abbrev divisor : DivHom (functions F) (phi F).toGrpOn := constDivHom (principalDivisor F)
/-- The actual non-realified whole-number-field arithmetic Frobenioid. -/
abbrev Arithmetic := Model (phi F) (functions F) (divisor F)

theorem arithmetic_isFrobenioid :
    IsFrobenioid (Model.toElem (phi F) (functions F) (divisor F)) := Model.isFrobenioid

theorem principal_mem_realSpan (x : Additive Fˣ) :
    realDivisor F (principalDivisor F x) ∈ ratFun F := by
  change realDivisor F (bundleDivisor F
    (ArithLineBundle.principal (x.toMul : F) x.toMul.ne_zero)) ∈ ratFun F
  rw [realDivisor_bundle]
  exact Submodule.subset_span ⟨⟨(x.toMul : F),x.toMul.ne_zero⟩,rfl⟩

/-- The actual principal divisor, now in its real span, is realification of F×. -/
def realFunction : Additive Fˣ →+ ratFun F where
  toFun x := ⟨realDivisor F (principalDivisor F x),principal_mem_realSpan F x⟩
  map_zero' := by
    apply Subtype.ext
    change realDivisor F (principalDivisor F 0) = 0
    rw [(principalDivisor F).map_zero,(realDivisor F).map_zero]
  map_add' x y := by
    apply Subtype.ext
    change realDivisor F (principalDivisor F (x+y)) =
      realDivisor F (principalDivisor F x) + realDivisor F (principalDivisor F y)
    rw [(principalDivisor F).map_add,(realDivisor F).map_add]

/-- Realification retains objects/degrees, sends true native functions to divisors. -/
def realify : Arithmetic F ⥤ GlobalRealified F where
  obj X := ⟨X.base,realDivisor F X.α⟩
  map {X Y} f :=
    { deg := f.deg
      base := f.base
      div := realDivisor F f.div
      div_mem := ⟨fun w => by
        change (0 : ℝ) ≤ (f.div.1 w : ℝ)
        exact_mod_cast f.div_mem.1 w,fun v => f.div_mem.2 v⟩
      u := realFunction F f.u
      rel := by
        change (f.deg : ℕ) • realDivisor F X.α + realDivisor F f.div =
          realDivisor F Y.α + realDivisor F (principalDivisor F f.u)
        have h := congrArg (realDivisor F) f.rel
        simpa only [map_add,map_nsmul,AddMonoidHom.id_apply] using h }
  map_id X := by
    apply Model.hom_ext <;> try rfl
    · exact (realDivisor F).map_zero
    · exact (realFunction F).map_zero
  map_comp f g := by
    apply Model.hom_ext <;> try rfl
    · change realDivisor F (g.div + (g.deg : ℕ) • f.div) =
        realDivisor F g.div + (g.deg : ℕ) • realDivisor F f.div
      rw [map_add,map_nsmul]
    · change realFunction F (g.u + (g.deg : ℕ) • f.u) =
        realFunction F g.u + (g.deg : ℕ) • realFunction F f.u
      rw [map_add,map_nsmul]

variable {F} {L : Type v} [Field L] [NumberField L] [Algebra F L]
variable (chosen : FinitePlace F → FinitePlace L)
variable [chosenOver : ∀ w, Fact (FinitePlace.LiesOver (chosen w) w)]

/-- ALL prescribed genuine finite/arch localization functors from the WHOLE field. -/
def localize (w : ActualArchGlobalLocalization.AllPlaces (F := F)) :
    Arithmetic F ⥤ ActualArchGlobalLocalization.localRealified chosen w :=
  realify F ⋙ ActualArchGlobalLocalization.localization chosen w

@[simp] theorem realify_degree {X Y : Arithmetic F} (f : X ⟶ Y) :
    ((realify F).map f).deg = f.deg := rfl
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesArithmetic
