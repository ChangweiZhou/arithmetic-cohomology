import GateANativeThetaOriginalLaurentFamilies
import GateANativeThetaLaurentFormalSection

/-! SOURCE ONLY. SAME original integer coefficients for both pole-cleared
coordinate sections, using ONE mark-independent scale. Their actual maximal
ideal decay is derived from the pinned two-endpoint sums, not assumed.
Negative branch0 is ignored by the finite polynomial construction. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients
open NumberField Iut.LocalConstruct Filter Topology
open ActualHolomorphicPrimeStrip ActualOriginalThetaQEvaluationPoints ActualNativeTateBase
open GateANativeThetaOriginalLaurentFamilies
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hb : Iut.IsBadK D (D.V.sectFin w))

def scaleLevel : ℕ := Classical.choose (exists_original_commonScale h27 D htwo w hb)

theorem scaleLevel_spec (n : ℤ) :
      ‖(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*originalXcoeff h27 D htwo w hb n‖≤1 ∧
      ‖(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*(originalXcoeff h27 D htwo w hb n*
        ((GateAFiniteThetaDivisionSourceLift.divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n)‖≤1 ∧
      ‖(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*originalYcoeff h27 D htwo w hb n‖≤1 ∧
      ‖(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*(originalYcoeff h27 D htwo w hb n*
        ((GateAFiniteThetaDivisionSourceLift.divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n)‖≤1 :=
  Classical.choose_spec (exists_original_commonScale h27 D htwo w hb) n

def xPlus (n : ℕ) : Integers D (D.V.sectFin w) :=
  ⟨(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*originalXcoeff h27 D htwo w hb n,
    (mem_integers_iff D (D.V.sectFin w) _).mpr (scaleLevel_spec h27 D htwo w hb n).1⟩

def xMinus (n : ℕ) : Integers D (D.V.sectFin w) :=
  ⟨(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*
    (originalXcoeff h27 D htwo w hb (-(n : ℤ))*
      ((GateAFiniteThetaDivisionSourceLift.divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^(-(n : ℤ))),
    (mem_integers_iff D (D.V.sectFin w) _).mpr (scaleLevel_spec h27 D htwo w hb (-(n : ℤ))).2.1⟩

def yPlus (n : ℕ) : Integers D (D.V.sectFin w) :=
  ⟨(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*originalYcoeff h27 D htwo w hb n,
    (mem_integers_iff D (D.V.sectFin w) _).mpr (scaleLevel_spec h27 D htwo w hb n).2.2.1⟩

def yMinus (n : ℕ) : Integers D (D.V.sectFin w) :=
  ⟨(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*
    (originalYcoeff h27 D htwo w hb (-(n : ℤ))*
      ((GateAFiniteThetaDivisionSourceLift.divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^(-(n : ℤ))),
    (mem_integers_iff D (D.V.sectFin w) _).mpr (scaleLevel_spec h27 D htwo w hb (-(n : ℤ))).2.2.2⟩

/-- Exact b(-n)/Q^n, preserving the source parameter and negative branch. -/
theorem xMinus_value (n : ℕ) : (xMinus h27 D htwo w hb n : K h27 D w) =
    (Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*
      (originalXcoeff h27 D htwo w hb (-(n : ℤ))/
        ((GateAFiniteThetaDivisionSourceLift.divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n) := by
  change _*(_*_)=_ 
  rw [zpow_neg,zpow_natCast,div_eq_mul_inv]

theorem yMinus_value (n : ℕ) : (yMinus h27 D htwo w hb n : K h27 D w) =
    (Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*
      (originalYcoeff h27 D htwo w hb (-(n : ℤ))/
        ((GateAFiniteThetaDivisionSourceLift.divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n) := by
  change _*(_*_)=_
  rw [zpow_neg,zpow_natCast,div_eq_mul_inv]

private theorem natural_cofinite : Tendsto (fun n : ℕ => (n : ℤ)) atTop cofinite := by
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro a b h
    omega
  simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite

private theorem negative_cofinite : Tendsto (fun n : ℕ => -(n : ℤ)) atTop cofinite := by
  have hi : Function.Injective (fun n : ℕ => -(n : ℤ)) := by
    intro a b h
    omega
  simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite

private theorem scaled_tail {F : Type*} [NormedField F] (b : ℤ→F) (hb : Summable b)
    (c : F) (neg : Bool) :
    Tendsto (fun n : ℕ => c*b (if neg then -(n : ℤ) else (n : ℤ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => b (if neg then -(n : ℤ) else (n : ℤ))) atTop (𝓝 0) := by
    cases neg
    · exact hb.tendsto_cofinite_zero.comp natural_cofinite
    · exact hb.tendsto_cofinite_zero.comp negative_cofinite
  simpa only [mul_zero] using (tendsto_const_nhds.mul ht)

private theorem actual_ideal_bound (a : Integers D (D.V.sectFin w)) (k : ℕ)
    (ha : ‖(a : K h27 D w)‖≤‖Iut.qrootOf D (D.V.sectFin w)‖^k) :
    a∈(maximalIdeal D (D.V.sectFin w))^k := by
  let r := parameter D (D.V.sectFin w) htwo hb
  have hr : (r : K h27 D w)≠0 := Iut.qrootOf_ne_zero D (D.V.sectFin w)
  have hd : (a : K h27 D w)/(r : K h27 D w)^k ∈ Integers D (D.V.sectFin w) := by
    apply (mem_integers_iff D (D.V.sectFin w) _).mpr
    rw [norm_div,norm_pow]
    exact (div_le_one (pow_pos (norm_pos_iff.mpr hr) k)).mpr ha
  have hm : a∈(Ideal.span {r})^k := by
    rw [Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨(a : K h27 D w)/(r : K h27 D w)^k,hd⟩,?_⟩
    apply Subtype.ext
    exact mul_div_cancel₀ _ (pow_ne_zero k hr)
  have hs : Ideal.span {r}≤maximalIdeal D (D.V.sectFin w) := Ideal.span_le.mpr (by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact parameter_mem D (D.V.sectFin w) htwo hb)
  exact (pow_le_pow_left' hs k) hm

/-- Actual maximal-ideal decay for all FOUR coefficient branches, with one scale. -/
theorem original_coefficients_decay : ∀ k : ℕ,∃ M : ℕ,∀ n≥M,
    xPlus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k ∧
    xMinus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k ∧
    yPlus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k ∧
    yMinus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k := by
  intro k
  have hxp : Tendsto (fun n => (xPlus h27 D htwo w hb n : K h27 D w)) atTop (𝓝 0) :=
    scaled_tail _ (originalX_endpoints h27 D htwo w hb).1 _ false
  have hxm : Tendsto (fun n => (xMinus h27 D htwo w hb n : K h27 D w)) atTop (𝓝 0) :=
    scaled_tail _ (originalX_endpoints h27 D htwo w hb).2 _ true
  have hyp : Tendsto (fun n => (yPlus h27 D htwo w hb n : K h27 D w)) atTop (𝓝 0) :=
    scaled_tail _ (originalY_endpoints h27 D htwo w hb).1 _ false
  have hym : Tendsto (fun n => (yMinus h27 D htwo w hb n : K h27 D w)) atTop (𝓝 0) :=
    scaled_tail _ (originalY_endpoints h27 D htwo w hb).2 _ true
  have hε : 0<‖Iut.qrootOf D (D.V.sectFin w)‖^k :=
    pow_pos (norm_pos_iff.mpr (Iut.qrootOf_ne_zero D (D.V.sectFin w))) k
  have hbnd {f : ℕ→K h27 D w} (h : Tendsto f atTop (𝓝 0)) :
      ∀ᶠ n in atTop,‖f n‖≤‖Iut.qrootOf D (D.V.sectFin w)‖^k := by
    have hh := (Metric.tendsto_nhds.mp h) _ hε
    filter_upwards [hh] with n hn
    exact (by simpa only [dist_zero_right] using hn : ‖f n‖<_).le
  have all : ∀ᶠ n in atTop,
      xPlus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k ∧
      xMinus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k ∧
      yPlus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k ∧
      yMinus h27 D htwo w hb n∈(maximalIdeal D (D.V.sectFin w))^k := by
    filter_upwards [hbnd hxp,hbnd hxm,hbnd hyp,hbnd hym] with n hx1 hx2 hy1 hy2
    exact ⟨actual_ideal_bound h27 D htwo w hb _ k hx1,
      actual_ideal_bound h27 D htwo w hb _ k hx2,actual_ideal_bound h27 D htwo w hb _ k hy1,
      actual_ideal_bound h27 D htwo w hb _ k hy2⟩
  exact eventually_atTop.mp all

end Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.scaleLevel
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.scaleLevel_spec
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.xPlus
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.xMinus
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.yPlus
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.yMinus
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.xMinus_value
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.yMinus_value
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentCoefficients.original_coefficients_decay
