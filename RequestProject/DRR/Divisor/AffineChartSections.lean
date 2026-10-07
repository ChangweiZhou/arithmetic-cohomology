module

public import RequestProject.DRR.Divisor.PositiveTwist
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Global sections of chart line bundles on an affine scheme

Let `Y` be an affine scheme with `B = Γ(Y, 𝒪_Y)`, and let `V` be a finite cover of `Y` by
quasi-compact, quasi-separated opens with quasi-compact pairwise intersections (for instance affine
opens). For a chart cocycle `k` on `V`, the global sections `ChartSec V k ⊤` of the chart line
bundle `chartModule V k` are a `B`-module.

* **`chartLoc_isLocalizedModule` (chart sections localize).** If `D(r) ⊆ V l₀`, then taking the
  `l₀`-th coordinate on `D(r)` is a localization of `ChartSec V k ⊤` at `r`. The proof works
  coordinatewise:
  - *vanishing* (`chartLoc_exists_pow`): every coordinate vanishes on `D(r)`, hence is killed by a
    power of `r` on its quasi-compact chart;
  - *extension* (`chartLoc_surj`): the coordinates of `r^n y` extend to the charts, and the
    compatibility defects are killed by a further power of `r`.
  Finitely many charts make both exponents uniform.
* **`chartMul_bijective`.** The coordinatewise product
  `ChartSec V k₁ ⊤ ⊗_B ChartSec V k₂ ⊤ ⟶ ChartSec V (k₁ k₂) ⊤` is bijective. Localized at each `r`
  with `D(r)` inside a chart it is the multiplication `B_r ⊗_B B_r ≅ B_r`, and these `r` generate
  the unit ideal.
* `chartSecTrivEquiv`: for a cocycle with trivial transitions, the global chart sections are `B`.
* **`chartSec_invertible`.** `ChartSec V k ⊤` is an invertible `B`-module, with inverse the chart
  sections of the inverse cocycle.

No quasi-coherence theory or tilde construction is used. The inputs are Mathlib's quasi-compact
vanishing and extension lemmas for the structure sheaf and the local-global principle
`bijective_of_isLocalized_span`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {Y : Scheme.{0}} {ι : Type} {V : ι → Y.Opens} (k : ChartCocycle V)
  (r : Γ(Y, ⊤)) (l₀ : ι) (hr : Y.basicOpen r ≤ V l₀)

/-- `r` restricted to an open. -/
abbrev resTop (W : Y.Opens) : Γ(Y, W) := resO le_top r

lemma basicOpen_resTop (W : Y.Opens) : Y.basicOpen (resTop r W) = W ⊓ Y.basicOpen r :=
  Y.basicOpen_res r (homOfLE le_top).op

lemma basicOpen_resTop_le (W : Y.Opens) : Y.basicOpen (resTop r W) ≤ Y.basicOpen r := by
  rw [basicOpen_resTop]; exact inf_le_right

/-- The localization map of chart sections at a basic open inside the chart `V l₀`. -/
def chartLoc : ChartSec V k ⊤ →ₗ[Γ(Y, ⊤)] Γ(Y, Y.basicOpen r) where
  toFun s := resO (le_inf le_top hr : Y.basicOpen r ≤ ⊤ ⊓ V l₀) (s.1 l₀)
  map_add' s t := map_add _ _ _
  map_smul' b s := by
    change resO _ (resO inf_le_left b * s.1 l₀) = resO (Y.basicOpen_le r) b * resO _ (s.1 l₀)
    rw [map_mul, resO_resO]

lemma chartLoc_apply (s : ChartSec V k ⊤) :
    chartLoc k r l₀ hr s = resO (le_inf le_top hr : Y.basicOpen r ≤ ⊤ ⊓ V l₀) (s.1 l₀) := rfl

include hr in
/-- The `i`-th coordinate of a chart section vanishing on `D(r)` vanishes on `D(r|_{V i})`. -/
lemma chart_res_eq_zero (d : ChartSec V k ⊤) (hd : chartLoc k r l₀ hr d = 0) (i : ι) :
    resO (Y.basicOpen_le (resTop r (⊤ ⊓ V i))) (d.1 i) = 0 := by
  have hle : Y.basicOpen (resTop r (⊤ ⊓ V i)) ≤ ⊤ ⊓ (V i ⊓ V l₀) := by
    rw [basicOpen_resTop]
    exact le_inf le_top (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hr))
  have hc := congrArg (resO hle) (d.compat i l₀)
  simp only [map_mul, resO_resO] at hc
  have hz : resO (hle.trans (twoChart_le₂ (V i) (V l₀) ⊤)) (d.1 l₀) = 0 := by
    have h2 := congrArg (resO (basicOpen_resTop_le r (⊤ ⊓ V i))) hd
    rw [chartLoc_apply, resO_resO, map_zero] at h2
    exact h2
  rw [show resO (Y.basicOpen_le (resTop r (⊤ ⊓ V i))) (d.1 i) =
    resO (hle.trans (twoChart_le₁ (V i) (V l₀) ⊤)) (d.1 i) from rfl, hc, hz, mul_zero]


include hr in
/-- **Vanishing.** A chart section vanishing on `D(r)` is killed by a power of `r`. -/
lemma chartLoc_exists_pow [Fintype ι] (hV : ∀ i, IsCompact (V i).1) (d : ChartSec V k ⊤)
    (hd : chartLoc k r l₀ hr d = 0) : ∃ n : ℕ, r ^ n • d = 0 := by
  have h : ∀ i, ∃ n : ℕ, resTop r (⊤ ⊓ V i) ^ n * d.1 i = 0 := fun i =>
    exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Y
      (by rw [top_inf_eq]; exact hV i) (d.1 i) (resTop r (⊤ ⊓ V i))
      (chart_res_eq_zero k r l₀ hr d hd i)
  choose n hn using h
  refine ⟨Finset.univ.sup n, ChartSec.ext' fun i => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))
  rw [ChartSec.smul_apply, map_pow, hm, pow_add, mul_comm (_ ^ n i), mul_assoc]
  change _ * (resTop r (⊤ ⊓ V i) ^ n i * d.1 i) = (0 : ChartSec V k ⊤).1 i
  rw [hn i, mul_zero]
  rfl


include hr in
lemma basicOpen_resTop_le_inter (i : ι) : Y.basicOpen (resTop r (⊤ ⊓ V i)) ≤ V i ⊓ V l₀ := by
  rw [basicOpen_resTop]
  exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hr)

include hr in
/-- **Extension.** Every section over `D(r)` becomes, after multiplication by a power of `r`, the
localization of a global chart section. -/
lemma chartLoc_surj [Fintype ι] (hV : ∀ i, IsCompact (V i).1) (hVq : ∀ i, IsQuasiSeparated (V i).1)
    (hVV : ∀ i j, IsCompact (V i ⊓ V j).1) (y : Γ(Y, Y.basicOpen r)) :
    ∃ (n : ℕ) (x : ChartSec V k ⊤), chartLoc k r l₀ hr x = resO (Y.basicOpen_le r) (r ^ n) * y := by
  -- local data on each chart
  let c : ∀ i, Γ(Y, Y.basicOpen (resTop r (⊤ ⊓ V i))) := fun i =>
    resO (basicOpen_resTop_le_inter r l₀ hr i) (k.transition i l₀) * resO (basicOpen_resTop_le r _) y
  have hext : ∀ i, ∃ (n : ℕ) (a : Γ(Y, ⊤ ⊓ V i)),
      resO (Y.basicOpen_le _) a = resO (Y.basicOpen_le _) (resTop r (⊤ ⊓ V i)) ^ n * c i := fun i =>
    exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Y (⊤ ⊓ V i)
      (by rw [top_inf_eq]; exact hV i) (by rw [top_inf_eq]; exact hVq i) (resTop r (⊤ ⊓ V i)) (c i)
  choose n a ha using hext
  let N := Finset.univ.sup n
  let a' : ∀ i, Γ(Y, ⊤ ⊓ V i) := fun i => resTop r (⊤ ⊓ V i) ^ (N - n i) * a i
  have ha' : ∀ i, resO (Y.basicOpen_le _) (a' i) =
      resO (Y.basicOpen_le _) (resTop r (⊤ ⊓ V i)) ^ N * c i := by
    intro i
    have hle : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
    simp only [a', map_mul, map_pow, ha i, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  -- the compatibility defect is killed by a power of `r`
  have hdef : ∀ i j, ∃ m : ℕ, resTop r (⊤ ⊓ (V i ⊓ V j)) ^ m *
      (resO (twoChart_le₁ (V i) (V j) ⊤) (a' i) - resO (twoChart_le₃ (V i) (V j) ⊤)
        (k.transition i j) * resO (twoChart_le₂ (V i) (V j) ⊤) (a' j)) = 0 := by
    intro i j
    apply exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Y
      (by rw [top_inf_eq]; exact hVV i j)
    have hT : Y.basicOpen (resTop r (⊤ ⊓ (V i ⊓ V j))) = (⊤ ⊓ (V i ⊓ V j)) ⊓ Y.basicOpen r :=
      basicOpen_resTop r _
    have hDi : Y.basicOpen (resTop r (⊤ ⊓ (V i ⊓ V j))) ≤ Y.basicOpen (resTop r (⊤ ⊓ V i)) := by
      rw [hT, basicOpen_resTop]
      exact inf_le_inf_right _ (inf_le_inf_left _ inf_le_left)
    have hDj : Y.basicOpen (resTop r (⊤ ⊓ (V i ⊓ V j))) ≤ Y.basicOpen (resTop r (⊤ ⊓ V j)) := by
      rw [hT, basicOpen_resTop]
      exact inf_le_inf_right _ (inf_le_inf_left _ inf_le_right)
    have hW : Y.basicOpen (resTop r (⊤ ⊓ (V i ⊓ V j))) ≤ V i ⊓ V j ⊓ V l₀ := by
      rw [hT]
      exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hr)
    have hi := congrArg (resO hDi) (ha' i)
    have hj := congrArg (resO hDj) (ha' j)
    have hcoc := k.composition i j l₀ (Y.basicOpen (resTop r (⊤ ⊓ (V i ⊓ V j))))
      (hW.trans (inf_le_left.trans inf_le_left)) (hW.trans (inf_le_left.trans inf_le_right))
      (hW.trans inf_le_right)
    simp only [c, map_mul, map_pow, resO_resO] at hi hj
    change resO _ (resO _ (a' i) - resO _ (k.transition i j) * resO _ (a' j)) = 0
    simp only [map_sub, map_mul, resO_resO]
    rw [hi, hj, ← hcoc]
    ring
  choose m hm using hdef
  let M := Finset.univ.sup (fun p : ι × ι => m p.1 p.2)
  have hM : ∀ i j, ∃ e, M = m i j + e := fun i j =>
    Nat.exists_eq_add_of_le (Finset.le_sup (f := fun p : ι × ι => m p.1 p.2)
      (Finset.mem_univ (i, j)))
  let x : ChartSec V k ⊤ := ⟨fun i => resTop r (⊤ ⊓ V i) ^ M * a' i, by
    intro i j
    obtain ⟨e, he⟩ := hM i j
    show resO _ (resTop r (⊤ ⊓ V i) ^ M * a' i) =
      resO _ (k.transition i j) * resO _ (resTop r (⊤ ⊓ V j) ^ M * a' j)
    rw [← sub_eq_zero]
    have h0 := congrArg (resTop r (⊤ ⊓ (V i ⊓ V j)) ^ e * ·) (hm i j)
    simp only [mul_zero] at h0
    rw [← h0]
    simp only [map_mul, map_pow, resO_resO, he, pow_add]
    ring⟩
  refine ⟨M + N, x, ?_⟩
  have hD0 : Y.basicOpen r ≤ Y.basicOpen (resTop r (⊤ ⊓ V l₀)) := by
    rw [basicOpen_resTop]
    exact le_inf (le_inf le_top hr) le_rfl
  have h0 := congrArg (resO hD0) (ha' l₀)
  simp only [c, map_mul, map_pow, resO_resO] at h0
  rw [chartLoc_apply]
  change resO _ (resTop r (⊤ ⊓ V l₀) ^ M * a' l₀) = _
  rw [map_mul, map_pow, resO_resO, show resO (le_inf le_top hr : Y.basicOpen r ≤ ⊤ ⊓ V l₀) (a' l₀) =
    resO (hD0.trans (Y.basicOpen_le _)) (a' l₀) from rfl, h0,
    k.identity l₀ (Y.basicOpen r) hr, resO_refl, map_pow, pow_add]
  ring


include hr in
/-- **Chart sections localize.** On an affine scheme, with a finite cover by quasi-compact,
quasi-separated opens with quasi-compact intersections, the coordinate on `D(r) ⊆ V l₀` is a
localization of the global chart sections at `r`. -/
theorem chartLoc_isLocalizedModule [Fintype ι] [IsAffine Y] (hV : ∀ i, IsCompact (V i).1)
    (hVq : ∀ i, IsQuasiSeparated (V i).1) (hVV : ∀ i j, IsCompact (V i ⊓ V j).1) :
    IsLocalizedModule (Submonoid.powers r) (chartLoc k r l₀ hr) where
  map_units x :=
    IsLocalizedModule.map_units (S := Submonoid.powers r)
      (Algebra.linearMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r)) x
  surj y := by
    obtain ⟨n, x, hx⟩ := chartLoc_surj k r l₀ hr hV hVq hVV y
    exact ⟨(x, ⟨r ^ n, n, rfl⟩), hx.symm⟩
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨n, hn⟩ := chartLoc_exists_pow k r l₀ hr hV (x₁ - x₂) (by rw [map_sub, h, sub_self])
    exact ⟨⟨r ^ n, n, rfl⟩, by rw [← sub_eq_zero, ← smul_sub]; exact hn⟩


section Mul

open scoped TensorProduct

variable {Y : Scheme.{0}} {ι : Type} {V : ι → Y.Opens}
  {k₁ k₂ k : ChartCocycle V}
  (hk : ∀ i j, k.transition i j = k₁.transition i j * k₂.transition i j)

/-- **Multiplication of global chart sections.** -/
def chartMul : ChartSec V k₁ ⊤ ⊗[Γ(Y, ⊤)] ChartSec V k₂ ⊤ →ₗ[Γ(Y, ⊤)] ChartSec V k ⊤ :=
  TensorProduct.lift (chartSecMulLinear hk ⊤)

@[simp] lemma chartMul_tmul (a : ChartSec V k₁ ⊤) (b : ChartSec V k₂ ⊤) :
    chartMul hk (a ⊗ₜ b) = chartSecMul hk a b := rfl

variable (V) in
/-- The functions whose basic open lies inside some chart. -/
def chartBasicSet : Set Γ(Y, ⊤) := {r | ∃ l, Y.basicOpen r ≤ V l}

lemma span_chartBasicSet [IsAffine Y] (hcov : (⨆ i, V i) = ⊤) : Ideal.span (chartBasicSet V) = ⊤ := by
  rw [← (isAffineOpen_top Y).iSup_basicOpen_eq_self_iff]
  apply le_antisymm (iSup_le fun _ => le_top)
  intro y _
  have : y ∈ ⨆ i, V i := by rw [hcov]; trivial
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp this
  obtain ⟨f, hf, hyf⟩ := (isAffineOpen_top Y).exists_basicOpen_le ⟨y, hl⟩ trivial
  exact Opens.mem_iSup.mpr ⟨⟨f, l, hf⟩, hyf⟩

/-- **The multiplication of global chart sections is bijective.** -/
theorem chartMul_bijective [Fintype ι] [IsAffine Y] (hcov : (⨆ i, V i) = ⊤) (hV : ∀ i, IsCompact (V i).1)
    (hVq : ∀ i, IsQuasiSeparated (V i).1) (hVV : ∀ i j, IsCompact (V i ⊓ V j).1) :
    Function.Bijective (chartMul hk) := by
  classical
  have hl : ∀ r : chartBasicSet V, ∃ l, Y.basicOpen r.1 ≤ V l := fun r => r.2
  choose l hl using hl
  haveI h₁ := fun r : chartBasicSet V => chartLoc_isLocalizedModule k₁ r.1 (l r) (hl r) hV hVq hVV
  haveI h₂ := fun r : chartBasicSet V => chartLoc_isLocalizedModule k₂ r.1 (l r) (hl r) hV hVq hVV
  haveI h₃ := fun r : chartBasicSet V => chartLoc_isLocalizedModule k r.1 (l r) (hl r) hV hVq hVV
  let m : ∀ r : chartBasicSet V,
      Γ(Y, Y.basicOpen r.1) ⊗[Γ(Y, ⊤)] Γ(Y, Y.basicOpen r.1) ≃ₗ[Γ(Y, ⊤)] Γ(Y, Y.basicOpen r.1) :=
    fun r => LinearEquiv.ofBijective _
      (IsLocalization.bijective_linearMap_mul' (Submonoid.powers r.1) Γ(Y, Y.basicOpen r.1))
  let f : ∀ r : chartBasicSet V, ChartSec V k₁ ⊤ ⊗[Γ(Y, ⊤)] ChartSec V k₂ ⊤ →ₗ[Γ(Y, ⊤)]
      Γ(Y, Y.basicOpen r.1) := fun r =>
    (m r).toLinearMap ∘ₗ TensorProduct.map (chartLoc k₁ r.1 (l r) (hl r)) (chartLoc k₂ r.1 (l r) (hl r))
  haveI hf : ∀ r : chartBasicSet V, IsLocalizedModule.Away r.1 (f r) := fun r =>
    IsLocalizedModule.of_linearEquiv (Submonoid.powers r.1) _ (m r)
  have hcomp : ∀ r : chartBasicSet V, chartLoc k r.1 (l r) (hl r) ∘ₗ chartMul hk = f r := by
    intro r
    apply TensorProduct.ext'
    intro a b
    change resO _ (a.1 (l r) * b.1 (l r)) = resO _ (a.1 (l r)) * resO _ (b.1 (l r))
    exact map_mul _ _ _
  refine bijective_of_isLocalized_span (chartBasicSet V) (span_chartBasicSet hcov)
    (fun r => Γ(Y, Y.basicOpen r.1)) f (fun r => Γ(Y, Y.basicOpen r.1))
    (fun r => chartLoc k r.1 (l r) (hl r)) (chartMul hk) (fun r => ?_)
  · have hid : IsLocalizedModule.map (Submonoid.powers r.1) (f r) (chartLoc k r.1 (l r) (hl r))
        (chartMul hk) = LinearMap.id := by
      apply IsLocalizedModule.ext (Submonoid.powers r.1) (f r)
        (IsLocalizedModule.map_units (chartLoc k r.1 (l r) (hl r)))
      rw [IsLocalizedModule.map_comp, hcomp, LinearMap.id_comp]
    rw [hid]
    exact Function.bijective_id

end Mul


section Invertible

open scoped TensorProduct

/-- An isomorphism of module sheaves is a linear equivalence on sections. -/
def appLinearEquiv {X : Scheme.{0}} {M N : X.Modules} (φ : M ≅ N) (W : X.Opens) :
    Γ(M, W) ≃ₗ[Γ(X, W)] Γ(N, W) where
  toFun := φ.hom.app W
  invFun := φ.inv.app W
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ.hom
  left_inv x := by
    change (φ.hom.app W ≫ φ.inv.app W) x = x
    rw [← Scheme.Modules.Hom.comp_app, φ.hom_inv_id]
    rfl
  right_inv x := by
    change (φ.inv.app W ≫ φ.hom.app W) x = x
    rw [← Scheme.Modules.Hom.comp_app, φ.inv_hom_id]
    rfl

lemma chartCocycle_ext {g g' : ChartCocycle V}
    (h : ∀ i j, g.transition i j = g'.transition i j) : g = g' := by
  cases g; cases g'; congr; funext i j; exact h i j

/-- Global sections of a chart module with trivial transitions are the global functions. -/
def chartSecTrivEquiv (hcov : (⨆ i, V i) = ⊤) (e : ChartCocycle V)
    (he : ∀ i j, e.transition i j = 1) : ChartSec V e ⊤ ≃ₗ[Γ(Y, ⊤)] Γ(Y, ⊤) := by
  have : e = lineFrameCocycle V (fun i => unitFrame (V i)) :=
    chartCocycle_ext (fun i j => (he i j).trans (unitFrameCocycle_transition i j).symm)
  subst this
  exact appLinearEquiv (lineFrameIso V (fun i => unitFrame (V i)) hcov) ⊤

/-- **Global chart sections form an invertible module.** -/
theorem chartSec_invertible [Fintype ι] [IsAffine Y] (hcov : (⨆ i, V i) = ⊤) (hV : ∀ i, IsCompact (V i).1)
    (hVq : ∀ i, IsQuasiSeparated (V i).1) (hVV : ∀ i j, IsCompact (V i ⊓ V j).1)
    (k : ChartCocycle V) : Module.Invertible Γ(Y, ⊤) (ChartSec V k ⊤) :=
  Module.Invertible.left
    ((LinearEquiv.ofBijective _ (chartMul_bijective (k := productChartCocycle k (cocycleInv k))
      (fun _ _ => rfl) hcov hV hVq hVV)).trans
      (chartSecTrivEquiv hcov _ (fun i j => cocycle_mul_inv_transition k i j)))

end Invertible

end ArithCoh.DRR.Divisor
