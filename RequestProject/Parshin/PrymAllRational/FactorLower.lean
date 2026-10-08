import RequestProject.Parshin.PrymDoubleConicPell.Cofactor
import RequestProject.Parshin.PrymFixedModelRealization.CompactRational
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymAllRational
open PrymDoubleConicPell

def unitCircle : Set (ℝ × ℝ) := {z | z.1^2 + z.2^2 = 1}

theorem unitCircle_compact : IsCompact unitCircle := by
  have hc : IsClosed unitCircle := isClosed_eq
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
    (show unitCircle ⊆ Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1 from ?_)
  intro z hz
  change z.1^2 + z.2^2 = 1 at hz
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

theorem compact_nonvanishing_max {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) (A B : X → ℝ)
    (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (hzero : ∀ x ∈ K, A x ≠ 0 ∨ B x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ max |A x| |B x| := by
  have hcontinuous : ContinuousOn (fun x => max |A x| |B x|) K := by
    intro x hx
    exact (hA x hx).abs.max (hB x hx).abs
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne hcontinuous
  refine ⟨max |A x| |B x|, ?_, fun y hy => hmin hy⟩
  rcases hzero x hx with ha | hb
  · exact (abs_pos.mpr ha).trans_le (le_max_left _ _)
  · exact (abs_pos.mpr hb).trans_le (le_max_right _ _)

def quadraticFactor {K : Type*} [CommRing K] (u v : K) : K := 2*u^2-v^2

theorem factors_no_common_zero (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
    quadraticFactor u v ≠ 0 ∨ homogeneousCofactorValue u v ≠ 0 := by
  by_cases ha : quadraticFactor u v = 0
  · right
    have hv : v ≠ 0 := by
      intro hv
      have hu : u = 0 := by unfold quadraticFactor at ha; rw [hv] at ha; nlinarith [sq_nonneg u]
      exact huv.elim (fun h => h hu) (fun h => h hv)
    have ht : (u/v)^2 = (1/2:ℝ) := by
      unfold quadraticFactor at ha
      field_simp [hv]
      nlinarith
    rw [homogeneousCofactorValue_quotient u v hv, ht, cofactorValue_half]
    exact mul_ne_zero (pow_ne_zero 24 hv) (ne_of_gt cofactorLower_pos)
  · exact Or.inl ha

theorem frozen_factor_max : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ unitCircle,
    c ≤ max |quadraticFactor z.1 z.2| |homogeneousCofactorValue z.1 z.2| := by
  apply compact_nonvanishing_max unitCircle_compact
    (show unitCircle.Nonempty from ⟨(1,0),by norm_num [unitCircle]⟩)
  · unfold quadraticFactor
    fun_prop
  · unfold homogeneousCofactorValue
    fun_prop
  · intro z hz
    apply factors_no_common_zero
    by_contra hn
    push_neg at hn
    change z.1^2+z.2^2=1 at hz
    rcases hn with ⟨hu,hv⟩
    simp [hu,hv] at hz

/-- Integer nonvanishing, not an irrationality estimate. -/
theorem integer_abs_ge_one (a : ℤ) (ha : a ≠ 0) : (1:ℝ) ≤ |(a:ℝ)| := by
  have hp : 0 < |a| := abs_pos.mpr ha
  have h : (1:ℤ) ≤ |a| := by omega
  exact_mod_cast h

/-- General two-factor scaling argument. The lower exponent is min(m,n).
The normalized max comes from the compact nonvanishing lemma above. -/
theorem scaled_integer_factor_lower (m n : ℕ) (a b : ℤ) (A B c R : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c) (hR : 1 ≤ R)
    (hmax : c ≤ max |A| |B|)
    (hA : (a:ℝ) = R^m*A) (hB : (b:ℝ) = R^n*B) :
    c*R^(min m n) ≤ |((a*b:ℤ):ℝ)| := by
  have ha1 := integer_abs_ge_one a ha
  have hb1 := integer_abs_ge_one b hb
  have hr : 0 ≤ R := by linarith
  have hpa : R^(min m n) ≤ R^m := pow_le_pow_right₀ hR (Nat.min_le_left _ _)
  have hpb : R^(min m n) ≤ R^n := pow_le_pow_right₀ hR (Nat.min_le_right _ _)
  rw [Int.cast_mul, abs_mul]
  rcases le_max_iff.mp hmax with hca | hcb
  · calc
      c*R^(min m n) ≤ c*R^m := mul_le_mul_of_nonneg_left hpa hc.le
      _ ≤ |A| * R^m := mul_le_mul_of_nonneg_right hca (pow_nonneg hr _)
      _ = |(a:ℝ)| := by rw [hA,abs_mul,abs_of_nonneg (pow_nonneg hr _)]; ring
      _ ≤ |(a:ℝ)| * |(b:ℝ)| := by nlinarith [abs_nonneg (a:ℝ)]
  · calc
      c*R^(min m n) ≤ c*R^n := mul_le_mul_of_nonneg_left hpb hc.le
      _ ≤ |B| * R^n := mul_le_mul_of_nonneg_right hcb (pow_nonneg hr _)
      _ = |(b:ℝ)| := by rw [hB,abs_mul,abs_of_nonneg (pow_nonneg hr _)]; ring
      _ ≤ |(a:ℝ)| * |(b:ℝ)| := by nlinarith [abs_nonneg (b:ℝ)]

theorem boundary_frame_eq (u v : ℝ) :
    PrymFixedModelRealization.boundaryHomogeneousValue u v = homogeneousBoundaryValue u v := by
  by_cases hv : v = 0
  · subst v
    have h := PrymFixedModelRealization.boundaryHomogeneousValue_scale u 1 0
    simp only [mul_one,mul_zero,PrymFixedModelRealization.boundaryHomogeneousValue_infinity] at h
    rw [h]
    norm_num [homogeneousBoundaryValue,PrymDoubleConic.leading,
      PrymDoubleConic.coefficients,Fin.sum_univ_succ]
    ring
  · have hu : v*(u/v)=u := by field_simp
    have h := PrymFixedModelRealization.boundaryHomogeneousValue_scale v (u/v) 1
    rw [hu,mul_one,PrymFixedModelRealization.boundaryHomogeneousValue_affine] at h
    rw [h,homogeneousBoundaryValue_quotient u v hv]
    congr 1
    simp [PrymDoubleConic.boundaryPolynomial,Polynomial.eval₂_comp,
      PrymDoubleConic.criticalReal_eval]

theorem frozen_integer_lower : ∃ c : ℝ, 0 < c ∧ ∀ u v : ℤ,
    homogeneousBoundary u v ≠ 0 →
    c*(PrymFixedModelRealization.radialLength (u:ℝ) (v:ℝ))^2 ≤ |(homogeneousBoundary u v:ℝ)| := by
  obtain ⟨c,hc,hmax⟩ := frozen_factor_max
  refine ⟨c,hc,?_⟩
  intro u v hp
  have ha : quadraticFactor u v ≠ 0 := by
    intro ha
    apply hp
    rw [homogeneousBoundary_factor]
    change quadraticFactor u v * homogeneousCofactor u v = 0
    rw [ha,zero_mul]
  have hb : homogeneousCofactor u v ≠ 0 := by
    intro hb
    apply hp
    rw [homogeneousBoundary_factor,hb,mul_zero]
  have huv : (u:ℝ) ≠ 0 ∨ (v:ℝ) ≠ 0 := by
    by_contra h
    push_neg at h
    have hu : u=0 := Int.cast_eq_zero.mp h.1
    have hv : v=0 := Int.cast_eq_zero.mp h.2
    exact ha (by simp [quadraticFactor,hu,hv])
  have hRpos := PrymFixedModelRealization.radialLength_pos huv
  have hR : 1 ≤ PrymFixedModelRealization.radialLength (u:ℝ) (v:ℝ) := by
    have hx := PrymFixedModelRealization.radialLength_maximum_bounds (u:ℝ) (v:ℝ)
    rcases huv with hu | hv
    · exact (integer_abs_ge_one u (Int.cast_ne_zero.mp hu)).trans
        ((le_max_left _ _).trans hx.1)
    · exact (integer_abs_ge_one v (Int.cast_ne_zero.mp hv)).trans
        ((le_max_right _ _).trans hx.1)
  let R := PrymFixedModelRealization.radialLength (u:ℝ) (v:ℝ)
  have hm := hmax (PrymFixedModelRealization.unitRepresentative (u:ℝ) (v:ℝ))
    (PrymFixedModelRealization.unitRepresentative_unit hRpos)
  have hRne : R ≠ 0 := ne_of_gt hRpos
  change c ≤ max |quadraticFactor ((u:ℝ)/R) ((v:ℝ)/R)|
    |homogeneousCofactorValue ((u:ℝ)/R) ((v:ℝ)/R)| at hm
  have hA : ((quadraticFactor u v : ℤ):ℝ) = R^2 * quadraticFactor ((u:ℝ)/R) ((v:ℝ)/R) := by
    simp only [quadraticFactor,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
    field_simp [hRne]
  have hB : (homogeneousCofactor u v:ℝ) = R^24 *
      homogeneousCofactorValue ((u:ℝ)/R) ((v:ℝ)/R) := by
    have hh := homogeneousCofactorValue_scale R ((u:ℝ)/R) ((v:ℝ)/R)
    have hu : R*((u:ℝ)/R)=(u:ℝ) := by field_simp [hRne]
    have hv : R*((v:ℝ)/R)=(v:ℝ) := by field_simp [hRne]
    rw [hu,hv] at hh
    simpa [homogeneousCofactor,homogeneousCofactorValue,Int.cast_sum,
      Int.cast_mul,Int.cast_pow] using hh
  have hl := scaled_integer_factor_lower 2 24 (quadraticFactor u v)
    (homogeneousCofactor u v) _ _ c R ha hb hc hR hm hA hB
  simpa [homogeneousBoundary_factor,quadraticFactor] using hl

theorem frozen_boundary_lower_log : ∃ c : ℝ, 0 < c ∧ ∀ u v : ℤ,
    homogeneousBoundary u v ≠ 0 →
    2*PrymFixedModelRealization.fubiniStudyHeight (u:ℝ) (v:ℝ) + Real.log c ≤
      Real.log |(homogeneousBoundary u v:ℝ)| := by
  obtain ⟨c,hc,h⟩ := frozen_integer_lower
  refine ⟨c,hc,?_⟩
  intro u v hp
  have hb := h u v hp
  have hR : 0 < PrymFixedModelRealization.radialLength (u:ℝ) (v:ℝ) := by
    by_contra hn
    have hz : PrymFixedModelRealization.radialLength (u:ℝ) (v:ℝ)=0 :=
      le_antisymm (le_of_not_gt hn) (Real.sqrt_nonneg _)
    have hs := PrymFixedModelRealization.radialLength_sq (u:ℝ) (v:ℝ)
    rw [hz] at hs
    have huR : (u:ℝ)=0 := by nlinarith [sq_nonneg (v:ℝ)]
    have hvR : (v:ℝ)=0 := by nlinarith [sq_nonneg (u:ℝ)]
    have hu : u=0 := Int.cast_eq_zero.mp huR
    have hv : v=0 := Int.cast_eq_zero.mp hvR
    exact hp (by rw [homogeneousBoundary_factor]; simp [hu,hv])
  have ht := Real.log_le_log (mul_pos hc (pow_pos hR 2)) hb
  rw [Real.log_mul (ne_of_gt hc) (pow_ne_zero 2 (ne_of_gt hR)),Real.log_pow] at ht
  simpa [PrymFixedModelRealization.fubiniStudyHeight,add_comm] using ht
end ArithCoh.Parshin.PrymAllRational
