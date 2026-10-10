import RequestProject.Parshin.PicardDelignePetri.Arithmetic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The compact-family consumer. All functions must be realized on the same
actual family; continuity and degree identities are explicit hypotheses. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.PicardDelignePetri

def profile (B P S delta : ℝ → ℝ) (x : ℝ) : ℝ :=
  B x-Real.log (P x)-Real.log (S x)/3-3*delta x

lemma profile_continuous (B P S delta : ℝ → ℝ)
    (hB : ContinuousOn B (Set.Icc (0:ℝ) 1))
    (hP : ContinuousOn P (Set.Icc (0:ℝ) 1))
    (hS : ContinuousOn S (Set.Icc (0:ℝ) 1))
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1))
    (hp : ∀ x∈Set.Icc (0:ℝ) 1,0<P x) (hs : ∀ x∈Set.Icc (0:ℝ) 1,0<S x) :
    ContinuousOn (profile B P S delta) (Set.Icc (0:ℝ) 1) := by
  have hlP := hP.log (fun x hx => (hp x hx).ne')
  have hlS := hS.log (fun x hx => (hs x hx).ne')
  unfold profile
  fun_prop

/-- The uniform full thickness-weighted bound is produced by compactness. -/
theorem uniform_defect_bound {ι : Type*} (B P S delta : ℝ → ℝ)
    (hB : ContinuousOn B (Set.Icc (0:ℝ) 1))
    (hP : ContinuousOn P (Set.Icc (0:ℝ) 1))
    (hS : ContinuousOn S (Set.Icc (0:ℝ) 1))
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1))
    (hp : ∀ x∈Set.Icc (0:ℝ) 1,0<P x) (hs : ∀ x∈Set.Icc (0:ℝ) 1,0<S x)
    (e w h₂ h d : ι → ℝ) (he : ∀ i,e i∈Set.Icc (0:ℝ) 1)
    (hpetri : ∀ i,h₂ i-4*h i=2*d i-Real.log (P (e i)))
    (hdeligne : ∀ i,w i=h₂ i-h i+B (e i))
    (hsigma : ∀ i,9*h i=3*d i-Real.log (S (e i))) :
    ∃ K : ℝ,∀ i,|w i-3*(d i+delta (e i))|≤K := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩)
    (profile_continuous B P S delta hB hP hS hd hp hs).abs
  refine ⟨|profile B P S delta x|,fun i => ?_⟩
  rw [exact_defect _ _ _ _ _ _ _ _ (hpetri i) (hdeligne i) (hsigma i)]
  exact hm (he i)

/-- Continuity derives the finite limit of the arithmetic defect from the
same three degree identities. -/
theorem defect_limit {ι : Type*} {l : Filter ι} (B P S delta : ℝ → ℝ)
    (hB : ContinuousOn B (Set.Icc (0:ℝ) 1))
    (hP : ContinuousOn P (Set.Icc (0:ℝ) 1))
    (hS : ContinuousOn S (Set.Icc (0:ℝ) 1))
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1))
    (hp : ∀ x∈Set.Icc (0:ℝ) 1,0<P x) (hs : ∀ x∈Set.Icc (0:ℝ) 1,0<S x)
    (e w h₂ h d : ι → ℝ) (he : Tendsto e l (𝓝[Set.Icc (0:ℝ) 1] 0))
    (hpetri : ∀ i,h₂ i-4*h i=2*d i-Real.log (P (e i)))
    (hdeligne : ∀ i,w i=h₂ i-h i+B (e i))
    (hsigma : ∀ i,9*h i=3*d i-Real.log (S (e i))) :
    Tendsto (fun i => w i-3*(d i+delta (e i))) l (𝓝 (profile B P S delta 0)) := by
  have hc := (profile_continuous B P S delta hB hP hS hd hp hs).continuousWithinAt
    (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by simp)
  have ht := hc.tendsto.comp he
  convert ht using 1
  funext i
  exact exact_defect _ _ _ _ _ _ _ _ (hpetri i) (hdeligne i) (hsigma i)

def familyDiscriminant (e : ℝ) : ℝ := 256-27*e^4

theorem discriminant_lower_bound {e : ℝ} (he : e∈Set.Icc (0:ℝ) 1) :
    229≤familyDiscriminant e := by
  have hpow : e^4≤1 := pow_le_one₀ he.1 he.2
  unfold familyDiscriminant
  linarith

def sigmaNorm (g : ℝ → ℝ) (e : ℝ) : ℝ :=
  familyDiscriminant e^2*(Real.sqrt (g e))^9/(3:ℝ)^18

theorem sigma_norm_positive (g : ℝ → ℝ) {e : ℝ}
    (he : e∈Set.Icc (0:ℝ) 1) (hg : 0<g e) : 0<sigmaNorm g e := by
  have hdisc : 0<familyDiscriminant e := lt_of_lt_of_le (by norm_num) (discriminant_lower_bound he)
  unfold sigmaNorm
  positivity

lemma sigma_norm_continuous (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc (0:ℝ) 1)) :
    ContinuousOn (sigmaNorm g) (Set.Icc (0:ℝ) 1) := by
  have hs := hg.sqrt
  unfold sigmaNorm familyDiscriminant
  fun_prop

def familyParameter (t : ℝ) : ℝ := t^(-(3/4:ℝ))

theorem parameter_mem {t : ℝ} (ht : 1≤t) : familyParameter t∈Set.Icc (0:ℝ) 1 := by
  constructor
  · exact (Real.rpow_pos_of_pos (by linarith) _).le
  · exact Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)

theorem parameter_limit : Tendsto familyParameter atTop (𝓝[Set.Icc (0:ℝ) 1] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact parameter_mem ht

end ArithCoh.Parshin.PicardDelignePetri
