import FaltingsArakelovVolumeClaimProof01

/-! # MJR (3), part 2: the Claim of p. 400 (T2-b)

`arakelovSmoothingClaim : ArakelovSmoothingClaim C σ hSmooth P A hConnected
(arakelovSmoothingKernels C σ hSmooth P A)`.

Proof (Faltings p. 400), by compactness of `X_σ × X_σ`:
* off the diagonal (`arakelovClaim_local_off`): `log G` is continuous
  (`arakelovGreenJointRegularity`) and the supports shrink uniformly, so `g̃_n ≥ log G - η`;
* at a diagonal point `p₀` (`arakelovClaim_local_diag`): in every frame chart `Φ_i` through
  `p₀`, `log G(x, y) = log |Φ_i x - Φ_i y| + h_i(x, y)` with `h_i` continuous
  (`arakelovJR_local_split`). Averaging in `y` (chart of `Q`) and then in `x` (chart of `P`),
  the planar inequality `arakelovLogConvolution_lower` (`arakelovClaim_planar_lower`) gives
  `log G(P, Q) ≤ (1-ε')² g̃_n(P, Q) + O(η + ε')`;
* `ε ≥ 1` is trivial from `g̃_n ≤ M`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The final real inequality. -/
theorem arakelovClaim_algebra {ε ε' η H M L S : ℝ} (hε' : 0 < ε') (hε'2 : ε' ≤ ε / 2)
    (hε'1 : ε' ≤ 1) (hS : S ≤ M) (hL : L ≤ (1 - ε') ^ 2 * S + (2 * η + 2 * ε' + 2 * ε' * H))
    (hsmall : 2 * η + 2 * ε' + 2 * ε' * H + 2 * ε' * |M| ≤ ε) :
    L ≤ (1 - ε) * S + ε + ε * M := by
  set d := (1 - ε') ^ 2 - (1 - ε) with hd
  have hd0 : 0 ≤ d := by rw [hd]; nlinarith [sq_nonneg ε']
  have hdS : d * S ≤ d * M := mul_le_mul_of_nonneg_left hS hd0
  have hsplit : (1 - ε') ^ 2 * S = (1 - ε) * S + d * S := by rw [hd]; ring
  have hεd : ε - d = 2 * ε' - ε' ^ 2 := by rw [hd]; ring
  have hM : -(2 * ε' * |M|) ≤ ε * M - d * M := by
    rw [← sub_mul, hεd]
    have h2 : 0 ≤ 2 * ε' - ε' ^ 2 := by nlinarith
    rcases le_or_gt 0 M with hM0 | hM0
    · have : 0 ≤ (2 * ε' - ε' ^ 2) * M := mul_nonneg h2 hM0
      have : 0 ≤ 2 * ε' * |M| := by positivity
      linarith
    · rw [abs_of_neg hM0]
      have : 0 ≤ ε' ^ 2 * (-M) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
  linarith

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovClaim2PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovClaim2PointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovClaim2PointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance arakelovClaim2PointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ
local instance arakelovClaim2PointCompact :
    CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "Φ" i => complexFibreLineFrameChart C σ hSmooth O (Subtype.val i)
local notation "Fr[" p "]" => arakelovSmoothingFrame C σ hSmooth P p
local notation "Kr" => arakelovSmoothingKernel C σ hSmooth P A
local notation "G[" x "," y "]" =>
  Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected x y)
local notation "I[" n "," q "," x "]" => arakelovClaimInner C σ hSmooth P A hConnected n q x
local notation "S[" n "," p "," q "]" =>
  ∫ x, arakelovSmoothingKernel C σ hSmooth P A n p x *
    arakelovClaimInner C σ hSmooth P A hConnected n q x
      ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)

/-- The local split in a frame chart of the partition. -/
theorem arakelovClaim_frame_split (i : P.frames) (p₀ : Pt) (hp : p₀ ∈ (Φ i).source) :
    ∃ U ∈ 𝓝 p₀, U ⊆ (Φ i).source ∧ ∃ h : Pt × Pt → ℝ, ContinuousOn h (U ×ˢ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G[x, y] = Real.log ‖(Φ i) x - (Φ i) y‖ + h (x, y) := by
  let B : ArakelovJRBase C σ hSmooth := ⟨(i.val).center, p₀, ⟨hp.1, trivial⟩⟩
  obtain ⟨U, hU, -, h, hh, hsplit⟩ := arakelovJR_local_split C σ hSmooth P A hConnected B
  refine ⟨U ∩ (Φ i).source, Filter.inter_mem hU ((Φ i).open_source.mem_nhds hp),
    inter_subset_right, h, hh.mono (prod_mono inter_subset_left inter_subset_left),
    fun x hx y hy hxy => ?_⟩
  exact hsplit x hx.1 y hy.1 hxy

/-! ### Off the diagonal -/

theorem arakelovClaim_local_off (ε M : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hM : ∀ p q : Pt, p ≠ q → G[p, q] ≤ M) (P₀ Q₀ : Pt) (hne : P₀ ≠ Q₀) :
    ∃ W ∈ 𝓝 (P₀, Q₀), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ W, x.1 ≠ x.2 →
      G[x.1, x.2] ≤ (1 - ε) * S[n, x.1, x.2] + ε + ε * M := by
  set η := ε / 4 with hηdef
  have hη : 0 < η := by rw [hηdef]; positivity
  have hJR := (arakelovGreenJointRegularity C σ hSmooth P A hConnected).1
  have hoff : IsOpen {x : Pt × Pt | x.1 ≠ x.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hcont : ContinuousAt (fun x : Pt × Pt => G[x.1, x.2]) (P₀, Q₀) :=
    hJR.continuousAt (hoff.mem_nhds (show (P₀, Q₀) ∈ {x : Pt × Pt | x.1 ≠ x.2} from hne))
  set L := G[P₀, Q₀]
  have hev : ∀ᶠ x : Pt × Pt in 𝓝 (P₀, Q₀), x.1 ≠ x.2 ∧ |G[x.1, x.2] - L| < η := by
    refine Filter.Eventually.and
      (hoff.mem_nhds (show (P₀, Q₀) ∈ {x : Pt × Pt | x.1 ≠ x.2} from hne)) ?_
    have := Metric.continuousAt_iff'.mp hcont η hη
    filter_upwards [this] with x hx
    rwa [Real.dist_eq] at hx
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨W₁, hW₁, N₁, hN₁⟩ := arakelovClaim_support_shrink C σ hSmooth P A P₀ hu
  obtain ⟨W₂, hW₂, N₂, hN₂⟩ := arakelovClaim_support_shrink C σ hSmooth P A Q₀ hv
  refine ⟨(W₁ ∩ u) ×ˢ (W₂ ∩ v), prod_mem_nhds (Filter.inter_mem hW₁ hu) (Filter.inter_mem hW₂ hv),
    max N₁ N₂, fun n hn x hx hx12 => ?_⟩
  obtain ⟨⟨hxW₁, hxu⟩, ⟨hxW₂, hxv⟩⟩ := hx
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hKQ1 := arakelovSmoothingKernel_mass C σ hSmooth P A n x.2
  have hKQi : Integrable (Kr n x.2) μA := by
    by_contra h; rw [integral_undef h] at hKQ1; exact zero_ne_one hKQ1
  have hKP1 := arakelovSmoothingKernel_mass C σ hSmooth P A n x.1
  have hKPi : Integrable (Kr n x.1) μA := by
    by_contra h; rw [integral_undef h] at hKP1; exact zero_ne_one hKP1
  -- inner averages
  have hin : ∀ y ∈ u, L - η ≤ I[n, x.2, y] := by
    intro y hy
    have h := arakelovClaim_inner_ge C σ hSmooth P A hConnected n x.2 y (fun _ => L - η)
      (hKQi.const_mul _) (fun z hzy hk => by
        have hz := hN₂ n hn₂ x.2 hxW₂ z hk
        have := (huv (show (y, z) ∈ u ×ˢ v from ⟨hy, hz⟩)).2
        rw [abs_lt] at this
        linarith)
    rwa [integral_const_mul, hKQ1, mul_one] at h
  have hout : L - η ≤ S[n, x.1, x.2] := by
    have h : (∫ y, Kr n x.1 y * (L - η) ∂μA) ≤ S[n, x.1, x.2] := by
      refine integral_mono (hKPi.mul_const _)
        (arakelovClaim_outer_integrable C σ hSmooth P A hConnected n x.1 x.2) fun y => ?_
      by_cases hk : Kr n x.1 y = 0
      · simp only [hk, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hin y (hN₁ n hn₁ x.1 hxW₁ y hk))
          (arakelovSmoothingKernel_nonneg C σ hSmooth P A n x.1 y)
    rwa [integral_mul_const, hKP1, one_mul] at h
  have hG : G[x.1, x.2] < L + η := by
    have := (huv (show (x.1, x.2) ∈ u ×ˢ v from ⟨hxu, hxv⟩)).2
    rw [abs_lt] at this
    linarith
  have hGM := hM x.1 x.2 hx12
  have h1 : (1 - ε) * G[x.1, x.2] ≤ (1 - ε) * (S[n, x.1, x.2] + 2 * η) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : ε * G[x.1, x.2] ≤ ε * M := mul_le_mul_of_nonneg_left hGM hε.le
  have h3 : (1 - ε) * (2 * η) ≤ ε := by
    rw [hηdef]; nlinarith
  rw [mul_add] at h1
  have hsplit : G[x.1, x.2] = (1 - ε) * G[x.1, x.2] + ε * G[x.1, x.2] := by ring
  linarith

/-! ### At a diagonal point -/

theorem arakelovClaim_local_diag (ε M : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hM : ∀ p q : Pt, p ≠ q → G[p, q] ≤ M) (p₀ : Pt) :
    ∃ W ∈ 𝓝 p₀, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
      G[p, q] ≤ (1 - ε) * S[n, p, q] + ε + ε * M := by
  set η := ε / 8 with hηdef
  have hη : 0 < η := by rw [hηdef]; positivity
  -- splits in every active frame
  have hsp : ∀ i : P.frames, ∃ U ∈ 𝓝 p₀, ∃ h : Pt × Pt → ℝ,
      (p₀ ∈ tsupport (P.weight i) → U ⊆ (Φ i).source ∧
        (∀ a ∈ U, ∀ b ∈ U, |h (a, b) - h (p₀, p₀)| < η / 2) ∧
        ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G[x, y] = Real.log ‖(Φ i) x - (Φ i) y‖ + h (x, y)) ∧
      (∀ p ∈ U, p ∈ tsupport (P.weight i) → p₀ ∈ tsupport (P.weight i)) := by
    intro i
    by_cases hi : p₀ ∈ tsupport (P.weight i)
    · obtain ⟨U, hU, hUs, h, hh, hsplit⟩ :=
        arakelovClaim_frame_split C σ hSmooth P A hConnected i p₀ (P.support i hi)
      have hca : ContinuousAt h (p₀, p₀) :=
        hh.continuousAt (prod_mem_nhds hU hU)
      have hev := Metric.continuousAt_iff'.mp hca (η / 2) (half_pos hη)
      obtain ⟨a, ha, b, hb, hab⟩ := mem_nhds_prod_iff.mp hev
      refine ⟨U ∩ (a ∩ b), Filter.inter_mem hU (Filter.inter_mem ha hb), h,
        fun _ => ⟨fun x hx => hUs hx.1, fun x hx y hy => ?_,
          fun x hx y hy hxy => hsplit x hx.1 y hy.1 hxy⟩, fun _ _ _ => hi⟩
      have := hab (show (x, y) ∈ a ×ˢ b from ⟨hx.2.1, hy.2.2⟩)
      change dist (h (x, y)) (h (p₀, p₀)) < η / 2 at this
      rwa [Real.dist_eq] at this
    · refine ⟨(tsupport (P.weight i))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hi, 0,
        fun h => absurd h hi, fun p hp hpt => absurd hpt hp⟩
  choose U hU h hh hact using hsp
  set H : ℝ := ∑ i : P.frames, (|h i (p₀, p₀)| + η) with hHdef
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) hη.le
  have hHb : ∀ i : P.frames, p₀ ∈ tsupport (P.weight i) → ∀ a ∈ U i, ∀ b ∈ U i,
      |h i (a, b)| ≤ H := by
    intro i hi a ha b hb
    have h1 := ((hh i hi).2.1 a ha b hb).le
    have h2 : |h i (p₀, p₀)| + η ≤ H :=
      Finset.single_le_sum (f := fun i => |h i (p₀, p₀)| + η) (fun j _ => add_nonneg (abs_nonneg _) hη.le)
        (Finset.mem_univ i)
    have h3 : |h i (a, b)| ≤ |h i (a, b) - h i (p₀, p₀)| + |h i (p₀, p₀)| := by
      have := abs_add_le (h i (a, b) - h i (p₀, p₀)) (h i (p₀, p₀))
      rwa [sub_add_cancel] at this
    linarith
  set ε' : ℝ := min (ε / 2) (ε / (8 * (1 + H + |M|))) with hε'def
  have hden : 0 < 8 * (1 + H + |M|) := by have := abs_nonneg M; linarith
  have hε'0 : 0 < ε' := lt_min (by linarith) (div_pos hε hden)
  have hε'2 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'1 : ε' < 1 := hε'2.trans_lt (by linarith)
  have hε'8 : ε' * (8 * (1 + H + |M|)) ≤ ε := by
    have := min_le_right (ε / 2) (ε / (8 * (1 + H + |M|)))
    rw [← hε'def, le_div_iff₀ hden] at this
    exact this
  set r : ℝ := (2 : ℝ) ^ (-1 / ε') with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  -- closeness in every chart through `p₀`
  have hcl : ∀ i : P.frames, ∃ V ∈ 𝓝 p₀, p₀ ∈ tsupport (P.weight i) →
      ∀ a ∈ V, ∀ b ∈ V, ‖(Φ i) a - (Φ i) b‖ ≤ r := by
    intro i
    by_cases hi : p₀ ∈ tsupport (P.weight i)
    · have hs := P.support i hi
      refine ⟨(Φ i).source ∩ (Φ i) ⁻¹' ball ((Φ i) p₀) (r / 2),
        ((Φ i).continuousOn.isOpen_inter_preimage (Φ i).open_source isOpen_ball).mem_nhds
          ⟨hs, mem_ball_self (half_pos hr0)⟩, fun _ a ha b hb => ?_⟩
      have h1 := ha.2; have h2 := hb.2
      rw [mem_preimage, mem_ball, dist_eq_norm] at h1 h2
      calc ‖(Φ i) a - (Φ i) b‖ = ‖((Φ i) a - (Φ i) p₀) - ((Φ i) b - (Φ i) p₀)‖ := by ring_nf
        _ ≤ ‖(Φ i) a - (Φ i) p₀‖ + ‖(Φ i) b - (Φ i) p₀‖ := norm_sub_le _ _
        _ ≤ r := by linarith
    · exact ⟨univ, univ_mem, fun h => absurd h hi⟩
  choose V hV hVcl using hcl
  set Ustar : Set Pt := ⋂ i, (U i ∩ V i)
  have hUstar : Ustar ∈ 𝓝 p₀ := Filter.iInter_mem.mpr fun i => Filter.inter_mem (hU i) (hV i)
  obtain ⟨W₀, hW₀, N₁, hN₁⟩ := arakelovClaim_support_shrink C σ hSmooth P A p₀ hUstar
  obtain ⟨N₂, hN₂⟩ := arakelovClaim_planar_lower C σ hSmooth P ε' hε'0 hε'1
  refine ⟨W₀ ∩ Ustar, Filter.inter_mem hW₀ hUstar, max N₁ N₂, fun n hn p hp q hq hpq => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hmem : ∀ x ∈ Ustar, ∀ i, x ∈ U i ∧ x ∈ V i := fun x hx i => mem_iInter.mp hx i
  set i := Fr[p]
  set j := Fr[q]
  have hi : p₀ ∈ tsupport (P.weight i) :=
    hact i p (hmem p hp.2 i).1 (arakelovSmoothingFrame_mem C σ hSmooth P p)
  have hj : p₀ ∈ tsupport (P.weight j) :=
    hact j q (hmem q hq.2 j).1 (arakelovSmoothingFrame_mem C σ hSmooth P q)
  obtain ⟨hUis, hhi, hspi⟩ := hh i hi
  obtain ⟨hUjs, hhj, hspj⟩ := hh j hj
  have hKQ1 := arakelovSmoothingKernel_mass C σ hSmooth P A n q
  have hKQi : Integrable (Kr n q) μA := by
    by_contra h; rw [integral_undef h] at hKQ1; exact zero_ne_one hKQ1
  have hKP1 := arakelovSmoothingKernel_mass C σ hSmooth P A n p
  have hKPi : Integrable (Kr n p) μA := by
    by_contra h; rw [integral_undef h] at hKP1; exact zero_ne_one hKP1
  have hqU := hmem q hq.2
  have hpU := hmem p hp.2
  -- the y-step: for `x ∈ U*`, `x ≠ q`
  have hy : ∀ x ∈ Ustar, x ≠ q →
      Real.log ‖(Φ i) x - (Φ i) q‖ + h i (p, q) - (2 * η + ε' + ε' * H) ≤
        (1 - ε') * I[n, q, x] := by
    intro x hx hxq
    have hxU := hmem x hx
    set c : ℝ := h j (x, q) - η
    have hlog := arakelovClaim_log_average C σ hSmooth P A n q ((Φ j) x)
    have hf : Integrable (fun y => (Real.log ‖(Φ j) x - (Φ j) y‖ + c) * Kr n q y) μA := by
      have := hlog.1.add (hKQi.const_mul c)
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply]; ring
    have hge := arakelovClaim_inner_ge C σ hSmooth P A hConnected n q x
      (fun y => Real.log ‖(Φ j) x - (Φ j) y‖ + c) hf (fun y hyx hk => by
        have hyU := hmem y (hN₁ n hn₁ q hq.1 y hk)
        rw [hspj x (hxU j).1 y (hyU j).1 (Ne.symm hyx)]
        have h1 := hhj x (hxU j).1 y (hyU j).1
        have h2 := hhj x (hxU j).1 q (hqU j).1
        rw [abs_lt] at h1 h2
        simp only [c]
        linarith)
    have hval : (∫ y, (Real.log ‖(Φ j) x - (Φ j) y‖ + c) * Kr n q y ∂μA) =
        (∫ w, Real.log ‖(Φ j) x - w‖ * arakelovClaimPlanar C σ hSmooth P n q w) + c := by
      have : (fun y => (Real.log ‖(Φ j) x - (Φ j) y‖ + c) * Kr n q y) =
          fun y => Real.log ‖(Φ j) x - (Φ j) y‖ * Kr n q y + c * Kr n q y := by
        funext y; ring
      rw [this, integral_add hlog.1 (hKQi.const_mul c), hlog.2, integral_const_mul, hKQ1, mul_one]
    rw [hval] at hge
    have hxq' : (Φ j) x ≠ (Φ j) q := fun he => hxq ((Φ j).injOn (hUjs (hxU j).1)
      (hUjs (hqU j).1) he)
    have hpl := hN₂ n hn₂ q ((Φ j) x) hxq' (hVcl j hj x (hxU j).2 q (hqU j).2)
    -- `log G(x, q)` in the two charts
    have hGx := hspj x (hxU j).1 q (hqU j).1 hxq
    have hGx' := hspi x (hxU i).1 q (hqU i).1 hxq
    have hb1 := hhi x (hxU i).1 q (hqU i).1
    have hb2 := hhi p (hpU i).1 q (hqU i).1
    rw [abs_lt] at hb1 hb2
    have hHj := hHb j hj x (hxU j).1 q (hqU j).1
    rw [abs_le] at hHj
    have e1 : 0 ≤ ε' * (H - h j (x, q)) := mul_nonneg hε'0.le (by linarith [hHj.2])
    have e2 : 0 ≤ ε' * η := mul_nonneg hε'0.le hη.le
    have hcx : (1 - ε') * c = (h j (x, q) - η) - ε' * h j (x, q) + ε' * η := by
      simp only [c]; ring
    have hmul : (1 - ε') *
        ((∫ w, Real.log ‖(Φ j) x - w‖ * arakelovClaimPlanar C σ hSmooth P n q w) + c) ≤
          (1 - ε') * I[n, q, x] :=
      mul_le_mul_of_nonneg_left hge (by linarith)
    rw [mul_add] at hmul
    have e3 : ε' * h j (x, q) = ε' * H - ε' * (H - h j (x, q)) := by ring
    linarith

  -- the x-step
  have hS1 : Real.log ‖(Φ i) q - (Φ i) p‖ + h i (p, q) - (2 * η + ε' + ε' * H) - ε' - ε' * H ≤
      (1 - ε') * ((1 - ε') * S[n, p, q]) := by
    set c' : ℝ := h i (p, q) - (2 * η + ε' + ε' * H) with hc'def
    have hlog := arakelovClaim_log_average C σ hSmooth P A n p ((Φ i) q)
    have hf : Integrable (fun x => (Real.log ‖(Φ i) q - (Φ i) x‖ + c') * Kr n p x) μA := by
      have := hlog.1.add (hKPi.const_mul c')
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply]; ring
    have hge : (∫ x, (Real.log ‖(Φ i) q - (Φ i) x‖ + c') * Kr n p x ∂μA) ≤
        (1 - ε') * S[n, p, q] := by
      rw [← integral_const_mul]
      refine integral_mono_ae hf
        ((arakelovClaim_outer_integrable C σ hSmooth P A hConnected n p q).const_mul _) ?_
      refine measure_mono_null (fun x hx => ?_) (arakelovJR_measure_singleton C σ hSmooth P A q)
      by_contra hxq
      apply hx
      change (Real.log ‖(Φ i) q - (Φ i) x‖ + c') * Kr n p x ≤
        (1 - ε') * (Kr n p x * I[n, q, x])
      by_cases hk : Kr n p x = 0
      · simp only [hk, mul_zero, zero_mul, le_refl]
      · have hxS := hN₁ n hn₁ p hp.1 x hk
        have this0 := hy x hxS hxq
        rw [norm_sub_rev] at this0
        have this : Real.log ‖(Φ i) q - (Φ i) x‖ + c' ≤ (1 - ε') * I[n, q, x] := by
          rw [hc'def]; linarith
        have hK0 := arakelovSmoothingKernel_nonneg C σ hSmooth P A n p x
        calc (Real.log ‖(Φ i) q - (Φ i) x‖ + c') * Kr n p x
            ≤ ((1 - ε') * I[n, q, x]) * Kr n p x := mul_le_mul_of_nonneg_right this hK0
          _ = (1 - ε') * (Kr n p x * I[n, q, x]) := by ring
    have hval : (∫ x, (Real.log ‖(Φ i) q - (Φ i) x‖ + c') * Kr n p x ∂μA) =
        (∫ w, Real.log ‖(Φ i) q - w‖ * arakelovClaimPlanar C σ hSmooth P n p w) + c' := by
      have : (fun x => (Real.log ‖(Φ i) q - (Φ i) x‖ + c') * Kr n p x) =
          fun x => Real.log ‖(Φ i) q - (Φ i) x‖ * Kr n p x + c' * Kr n p x := by
        funext y; ring
      rw [this, integral_add hlog.1 (hKPi.const_mul c'), hlog.2, integral_const_mul, hKP1,
        mul_one]
    rw [hval] at hge
    have hqp : (Φ i) q ≠ (Φ i) p := fun he => hpq ((Φ i).injOn (hUis (hpU i).1)
      (hUis (hqU i).1) he.symm)
    have hpl := hN₂ n hn₂ p ((Φ i) q) hqp (hVcl i hi q (hqU i).2 p (hpU i).2)
    have hmul := mul_le_mul_of_nonneg_left hge (by linarith : (0 : ℝ) ≤ 1 - ε')
    rw [mul_add] at hmul
    have hHi := hHb i hi p (hpU i).1 q (hqU i).1
    rw [abs_le] at hHi
    have e1 : 0 ≤ ε' * (H - h i (p, q)) := mul_nonneg hε'0.le (by linarith [hHi.2])
    have e2 : 0 ≤ ε' * (2 * η + ε' + ε' * H) :=
      mul_nonneg hε'0.le (by have := mul_nonneg hε'0.le hH0; linarith)
    have hcx : (1 - ε') * c' = c' - ε' * h i (p, q) + ε' * (2 * η + ε' + ε' * H) := by
      rw [hc'def]; ring
    have e3 : ε' * h i (p, q) = ε' * H - ε' * (H - h i (p, q)) := by ring
    linarith
  -- conclusion
  have hGpq := hspi p (hpU i).1 q (hqU i).1 hpq
  have hSM := arakelovClaim_smoothed_le C σ hSmooth P A hConnected M hM n p q
  refine arakelovClaim_algebra (ε' := ε') (η := η) (H := H) hε'0 hε'2 hε'1.le hSM ?_ ?_
  · rw [norm_sub_rev] at hS1
    have : (1 - ε') * ((1 - ε') * S[n, p, q]) = (1 - ε') ^ 2 * S[n, p, q] := by ring
    linarith
  · have h8 : ε' * (8 * (1 + H + |M|)) = 8 * ε' + 8 * (ε' * H) + 8 * (ε' * |M|) := by ring
    have : 2 * ε' * H = 2 * (ε' * H) := by ring
    have : 2 * ε' * |M| = 2 * (ε' * |M|) := by ring
    linarith

/-! ### Compactness -/

/-- **MJR (3): the Claim of p. 400** for the constructed kernels; this closes T2-b. -/
theorem arakelovSmoothingClaim :
    ArakelovSmoothingClaim C σ hSmooth P A hConnected (arakelovSmoothingKernels C σ hSmooth P A) := by
  intro ε M hε hM
  have hrw : ∀ n p q, (∫ x, ∫ y, (arakelovSmoothingKernels C σ hSmooth P A).kernel n p x *
      (arakelovGreenKernel C σ hSmooth P A hConnected x y).re *
        (arakelovSmoothingKernels C σ hSmooth P A).kernel n q y ∂μA ∂μA) = S[n, p, q] :=
    fun n p q => arakelovClaim_double_eq C σ hSmooth P A hConnected n p q
  simp_rw [hrw]
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨0, fun n _ p q hpq => ?_⟩
    have hS := arakelovClaim_smoothed_le C σ hSmooth P A hConnected M hM n p q
    have hG := hM p q hpq
    nlinarith
  · let Good : Set (Pt × Pt) → Prop := fun s => ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ s, x.1 ≠ x.2 →
      G[x.1, x.2] ≤ (1 - ε) * S[n, x.1, x.2] + ε + ε * M
    have hgood : Good univ := by
      refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
      · exact ⟨0, fun _ _ x hx => absurd hx (notMem_empty x)⟩
      · rintro s t hst ⟨N, hN⟩
        exact ⟨N, fun n hn x hx => hN n hn x (hst hx)⟩
      · rintro s t ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
        refine ⟨max N₁ N₂, fun n hn x hx => ?_⟩
        rcases hx with hx | hx
        · exact hN₁ n ((le_max_left _ _).trans hn) x hx
        · exact hN₂ n ((le_max_right _ _).trans hn) x hx
      · rintro ⟨P₀, Q₀⟩ -
        rw [nhdsWithin_univ]
        by_cases hne : P₀ = Q₀
        · subst hne
          obtain ⟨W, hW, N, hN⟩ :=
            arakelovClaim_local_diag C σ hSmooth P A hConnected ε M hε hε1 hM P₀
          exact ⟨W ×ˢ W, prod_mem_nhds hW hW, N, fun n hn x hx hx12 =>
            hN n hn x.1 hx.1 x.2 hx.2 hx12⟩
        · obtain ⟨W, hW, N, hN⟩ :=
            arakelovClaim_local_off C σ hSmooth P A hConnected ε M hε hε1 hM P₀ Q₀ hne
          exact ⟨W, hW, N, hN⟩
    obtain ⟨N, hN⟩ := hgood
    exact ⟨N, fun n hn p q hpq => hN n hn (p, q) (mem_univ _) hpq⟩

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
