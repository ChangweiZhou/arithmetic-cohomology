import RequestProject.Parshin.PicardDirectDeligneSection.LocalOrder
import RequestProject.Parshin.PicardDelignePetri.CompactFamily

/-! Conditional direct-section arithmetic and metric consumer. N must be
the actual transported Deligne norm, not an unrelated continuous function. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.PicardDirectDeligneSection

def directProfile (N delta : ℝ → ℝ) (c x : ℝ) : ℝ :=
  -(1/3)*Real.log (N x)-3*delta x+c/3

lemma direct_profile_continuous (N delta : ℝ → ℝ)
    (hN : ContinuousOn N (Set.Icc (0:ℝ) 1))
    (hp : ∀ x∈Set.Icc (0:ℝ) 1,0<N x)
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1)) (c : ℝ) :
    ContinuousOn (directProfile N delta c) (Set.Icc (0:ℝ) 1) := by
  have hl := hN.log (fun x hx => (hp x hx).ne')
  unfold directProfile
  fun_prop

/-- Both a positive lower norm bound and a finite upper norm bound are
derived, not supplied as the desired asymptotic conclusion. -/
theorem norm_compact_bounds (N : ℝ → ℝ)
    (hN : ContinuousOn N (Set.Icc (0:ℝ) 1))
    (hp : ∀ x∈Set.Icc (0:ℝ) 1,0<N x) :
    ∃ m M : ℝ,0<m ∧ ∀ x∈Set.Icc (0:ℝ) 1,m≤N x ∧ N x≤M := by
  have hnon : (Set.Icc (0:ℝ) 1).Nonempty := ⟨0,by simp⟩
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn hnon hN
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn hnon hN
  exact ⟨N a,N b,hp a ha,fun x hx => ⟨hmin hx,hmax hx⟩⟩

theorem direct_uniform_bound {ι : Type*} (N delta : ℝ → ℝ)
    (hN : ContinuousOn N (Set.Icc (0:ℝ) 1))
    (hp : ∀ x∈Set.Icc (0:ℝ) 1,0<N x)
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1)) (c : ℝ)
    (e w d : ι → ℝ) (he : ∀ i,e i∈Set.Icc (0:ℝ) 1)
    (hdegree : ∀ i,3*w i=9*d i-Real.log (N (e i))+c) :
    ∃ K : ℝ,∀ i,|w i-3*(d i+delta (e i))|≤K := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩)
    (direct_profile_continuous N delta hN hp hd c).abs
  refine ⟨|directProfile N delta c x|,fun i => ?_⟩
  rw [direct_defect _ _ _ _ _ (hdegree i)]
  exact hm (he i)

theorem direct_defect_limit {ι : Type*} {l : Filter ι} (N delta : ℝ → ℝ)
    (hN : ContinuousOn N (Set.Icc (0:ℝ) 1))
    (hp : ∀ x∈Set.Icc (0:ℝ) 1,0<N x)
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1)) (c : ℝ)
    (e w d : ι → ℝ) (he : Tendsto e l (𝓝[Set.Icc (0:ℝ) 1] 0))
    (hdegree : ∀ i,3*w i=9*d i-Real.log (N (e i))+c) :
    Tendsto (fun i => w i-3*(d i+delta (e i))) l (𝓝 (directProfile N delta c 0)) := by
  have hc := (direct_profile_continuous N delta hN hp hd c).continuousWithinAt
    (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by simp)
  convert hc.tendsto.comp he using 1
  funext i
  exact direct_defect _ _ _ _ _ (hdegree i)

/-- Metric-ratio sign agrees with the earlier Deligne/Petri reduction.
Identification of this positive scalar with the actual Psi norm is separate. -/
def compositeNorm (B P S : ℝ → ℝ) (x : ℝ) : ℝ :=
  (P x*Real.exp (-B x))^3*S x

lemma composite_norm_positive (B P S : ℝ → ℝ) {x : ℝ}
    (hp : 0<P x) (hs : 0<S x) : 0<compositeNorm B P S x := by
  unfold compositeNorm
  positivity

lemma composite_norm_log (B P S : ℝ → ℝ) {x : ℝ}
    (hp : 0<P x) (hs : 0<S x) :
    Real.log (compositeNorm B P S x)=3*Real.log (P x)+Real.log (S x)-3*B x := by
  unfold compositeNorm
  rw [Real.log_mul (pow_ne_zero 3 (mul_ne_zero hp.ne' (Real.exp_pos _).ne')) hs.ne',
    Real.log_pow,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  norm_num
  ring

theorem direct_profile_matches (B P S delta : ℝ → ℝ) {x : ℝ}
    (hp : 0<P x) (hs : 0<S x) :
    directProfile (compositeNorm B P S) delta 0 x=PicardDelignePetri.profile B P S delta x := by
  unfold directProfile PicardDelignePetri.profile
  rw [composite_norm_log B P S hp hs]
  ring

end ArithCoh.Parshin.PicardDirectDeligneSection
