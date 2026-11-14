module

public import RequestProject.Theta.Support.RiemannAssembly
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Theta route to reciprocity, layer 1: genericity of the auxiliary divisor

For the normalised third-kind differential `d log [θ(ℓ − e)/θ(ℓ − e')]` we need a divisor
`Y = Y₁ + … + Y_{g−1}` such that `p + Y` and `q + Y` are non-special in the theta sense: with
`e = AJ(p) + AJ(Y) + κ₀`, `e' = AJ(q) + AJ(Y) + κ₀`, both `θ(AJ(·) − e)`, `θ(AJ(·) − e')` are
`≢ 0`. Then (Riemann's theorem and the degree count) their zero divisors are exactly
`p + Y` and `q + Y`, reduced.

* `goodPt m p₀ x`: `θ(AJ(·) − x) ≢ 0` (for `x ∈ Jac`);
* **`zeros_of_riemann`**: `p` and every `Yᵢ` are zeros of `θ(AJ(·) − e)` (Riemann's theorem);
* **`exists_good_ne`**: for every `p` some `Y` makes `p + Y` good (else, by Riemann's theorem,
  `Θ` is stable under all translations `AJ(w) − AJ(p)`, so `Θ = Jac` by Jacobi inversion);
* **`interior_bad_eq_empty`**: the bad `Y` have empty interior (identity theorem on `M`, one
  coordinate at a time);
* **`exists_generic`**: some injective `Y` avoiding finitely many closed sets with empty
  interior makes `p + Y` and `q + Y` good (Baire on `M^{g−1}`);
* **`interior_chartImage_eq_empty`**: the image of a chart segment has empty interior
  (Hausdorff dimension `≤ 1`);
* **`zeros_eq_of_good`**: for good `p + Y` with `Y` injective and `p ∉ Y`, the zero set is
  `{p} ∪ Y` and every order is `1`.
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-! ### Open sets of a surface are infinite; chart images of segments are thin -/

/-- A non-empty open subset of the surface is infinite. -/
theorem infinite_of_isOpen_surface (S : FiniteHolAtlas M) {V : Set M} (hV : IsOpen V) (hne : V.Nonempty) : V.Infinite := by
  obtain ⟨x, hx⟩ := hne
  set i := atlasChartIdx S x
  have hxs : x ∈ (S.chart i).source := mem_atlasChartIdx S x
  have hopen : IsOpen ((S.chart i) '' (V ∩ (S.chart i).source)) :=
    (S.chart i).isOpen_image_of_subset_source (hV.inter (S.chart i).open_source)
      inter_subset_right
  have hinf : ((S.chart i) '' (V ∩ (S.chart i).source)).Infinite :=
    infinite_of_mem_nhds (S.chart i x) (hopen.mem_nhds ⟨x, ⟨hx, hxs⟩, rfl⟩)
  exact (hinf.of_image _).mono inter_subset_left

theorem interior_singleton_surface (S : FiniteHolAtlas M) (x : M) : interior ({x} : Set M) = ∅ := by
  by_contra h
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 h
  exact (infinite_of_isOpen_surface S isOpen_interior ⟨y, hy⟩).mono interior_subset
    (Set.finite_singleton x)

/-- **The image of a chart segment has empty interior.** -/
theorem interior_chartImage_eq_empty (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : γ '' Icc 0 1 ⊆ (S.chart i).target) :
    interior ((S.chart i).symm '' (γ '' Icc 0 1)) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  set W := interior ((S.chart i).symm '' (γ '' Icc 0 1))
  have hWs : W ⊆ (S.chart i).source := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := interior_subset hy
    exact (S.chart i).map_target (hmem hz)
  have hopen : IsOpen ((S.chart i) '' W) :=
    (S.chart i).isOpen_image_of_subset_source isOpen_interior hWs
  have hsub : (S.chart i) '' W ⊆ γ '' Icc 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := interior_subset hy
    rwa [(S.chart i).right_inv (hmem hz)]
  have hint : (interior (γ '' Icc 0 1)).Nonempty :=
    ⟨S.chart i x, interior_maximal hsub hopen ⟨x, hx, rfl⟩⟩
  have h2 := Real.dimH_of_nonempty_interior hint
  rw [Complex.finrank_real_complex] at h2
  have h1 : dimH (γ '' Icc (0 : ℝ) 1) ≤ dimH (Icc (0 : ℝ) 1) :=
    (hγ.contDiffOn (s := univ)).dimH_image_le convex_univ (subset_univ _)
  have h3 : dimH (Icc (0 : ℝ) 1) ≤ 1 := Real.dimH_univ ▸ dimH_mono (subset_univ _)
  rw [h2] at h1
  have := h1.trans h3
  norm_num at this

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable (m : NondegChainMarking S κ) (p₀ : M)

/-- `θ(AJ(·) − x) ≢ 0`. -/
def goodPt (x : Jac m.periodMatrix) : Prop :=
  ∃ w, m.abelJacobi p₀ w - x ∉ thetaDivisor m.periodMatrix

theorem mem_goodSet_iff_goodPt (e : κ → ℂ) : e ∈ m.goodSet p₀ ↔ m.goodPt p₀ (Jac.mk _ e) :=
  Iff.rfl

theorem ajSum_update {n : ℕ} (Y : Fin n → M) (i : Fin n) (y : M) :
    m.ajSum p₀ (Function.update Y i y) =
      m.ajSum p₀ Y - m.abelJacobi p₀ (Y i) + m.abelJacobi p₀ y := by
  classical
  unfold ajSum
  have h1 : (fun j => m.abelJacobi p₀ (Function.update Y i y j)) =
      Function.update (fun j => m.abelJacobi p₀ (Y j)) i (m.abelJacobi p₀ y) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [h1, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  abel

/-- **Riemann's theorem gives the zeros**: with `x = AJ(p) + AJ(Y) + κ₀`, `p` and every `Yᵢ` lie
on `AJ(·) − x ∈ Θ`. -/
theorem zeros_of_riemann (hg : 0 < genus S) (p : M) (Y : Fin (genus S - 1) → M) :
    m.abelJacobi p₀ p - (m.abelJacobi p₀ p + m.ajSum p₀ Y + m.riemannConst₀ p₀) ∈
        thetaDivisor m.periodMatrix ∧
      ∀ i, m.abelJacobi p₀ (Y i) - (m.abelJacobi p₀ p + m.ajSum p₀ Y + m.riemannConst₀ p₀) ∈
        thetaDivisor m.periodMatrix := by
  constructor
  · rw [← thetaDivisor_neg m.isSiegel.1, (m.riemann_theorem_const p₀ hg _)]
    exact ⟨Y, by abel⟩
  · intro i
    rw [← thetaDivisor_neg m.isSiegel.1, (m.riemann_theorem_const p₀ hg _)]
    refine ⟨Function.update Y i p, ?_⟩
    rw [ajSum_update]
    abel

/-- `Θ` is a set of the form `{x | ...}`: the slice in one point is finite or everything. -/
theorem slice_finite_or_univ (c : Jac m.periodMatrix) :
    {y : M | m.abelJacobi p₀ y - c ∈ thetaDivisor m.periodMatrix}.Finite ∨
      ∀ y, m.abelJacobi p₀ y - c ∈ thetaDivisor m.periodMatrix := by
  obtain ⟨e, rfl⟩ := Jac.mk_surjective _ c
  by_cases h : ∃ y, m.abelJacobi p₀ y - Jac.mk _ e ∉ thetaDivisor m.periodMatrix
  · exact Or.inl (finite_thetaZeros e h)
  · push_neg at h
    exact Or.inr h

theorem slice_univ_of_open (c : Jac m.periodMatrix) {V : Set M} (hV : IsOpen V) (hne : V.Nonempty)
    (hsub : ∀ y ∈ V, m.abelJacobi p₀ y - c ∈ thetaDivisor m.periodMatrix) :
    ∀ y, m.abelJacobi p₀ y - c ∈ thetaDivisor m.periodMatrix := by
  rcases m.slice_finite_or_univ p₀ c with h | h
  · exact absurd (h.subset hsub) (infinite_of_isOpen_surface S hV hne)
  · exact h

/-- **Some `Y` makes `p + Y` good.** -/
theorem exists_good (hg : 0 < genus S) (p : M) :
    ∃ Y : Fin (genus S - 1) → M,
      m.goodPt p₀ (m.abelJacobi p₀ p + m.ajSum p₀ Y + m.riemannConst₀ p₀) := by
  by_contra hall
  push_neg at hall
  simp only [goodPt, not_exists, not_not] at hall
  set A := m.abelJacobi p₀
  set Θs := thetaDivisor m.periodMatrix
  have hstep : ∀ x ∈ Θs, ∀ w, x + (A w - A p) ∈ Θs := by
    intro x hx w
    rw [← thetaDivisor_neg m.isSiegel.1, m.riemann_theorem_const p₀ hg] at hx
    obtain ⟨Y, hY⟩ := hx
    have := hall Y w
    have heq : x + (A w - A p) = A w - (A p + m.ajSum p₀ Y + m.riemannConst₀ p₀) := by
      rw [show x = -(m.ajSum p₀ Y + m.riemannConst₀ p₀) from by rw [← hY, neg_neg]]
      abel
    rwa [heq]
  have hiter : ∀ (n : ℕ) (W : Fin n → M), ∀ x ∈ Θs, x + (m.ajSum p₀ W - n • A p) ∈ Θs := by
    intro n
    induction n with
    | zero => intro W x hx; simpa [ajSum] using hx
    | succ n ih =>
      intro W x hx
      have h1 := ih (fun i => W i.succ) (x + (A (W 0) - A p)) (hstep x hx (W 0))
      have hs : m.ajSum p₀ W = A (W 0) + m.ajSum p₀ (fun i => W i.succ) := by
        simp only [ajSum, Fin.sum_univ_succ, A]
      rw [hs, succ_nsmul]
      convert h1 using 1
      abel
  have hx₀ : m.ajSum p₀ (fun _ : Fin (genus S - 1) => p) + m.riemannConst₀ p₀ ∈ Θs :=
    (m.riemann_theorem_const p₀ hg _).2 ⟨_, rfl⟩
  apply thetaDivisor_ne_univ m.isSiegel
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨W, hW⟩ := m.jacobi_inversion p₀
    (z - (m.ajSum p₀ (fun _ : Fin (genus S - 1) => p) + m.riemannConst₀ p₀) + genus S • A p)
  have := hiter _ W _ hx₀
  rw [hW] at this
  convert this using 1
  abel

/-- The good `Y` form an open set. -/
theorem isOpen_good (c : Jac m.periodMatrix) {n : ℕ} :
    IsOpen {Y : Fin n → M | m.goodPt p₀ (c + m.ajSum p₀ Y)} := by
  have : {Y : Fin n → M | m.goodPt p₀ (c + m.ajSum p₀ Y)} =
      ⋃ w, {Y | m.abelJacobi p₀ w - (c + m.ajSum p₀ Y) ∈ (thetaDivisor m.periodMatrix)ᶜ} := by
    ext Y; simp [goodPt]
  rw [this]
  refine isOpen_iUnion fun w => ?_
  exact (thetaDivisor_isClosed m.isSiegel).isOpen_compl.preimage
    (continuous_const.sub (continuous_const.add (continuous_ajSum m p₀ n)))

/-- **The bad `Y` have empty interior.** -/
theorem interior_bad_eq_empty (hg : 0 < genus S) (p : M) :
    interior {Y : Fin (genus S - 1) → M |
      ¬ m.goodPt p₀ (m.abelJacobi p₀ p + m.riemannConst₀ p₀ + m.ajSum p₀ Y)} = ∅ := by
  classical
  set n := genus S - 1
  set c := m.abelJacobi p₀ p + m.riemannConst₀ p₀
  set Z := {Y : Fin n → M | ¬ m.goodPt p₀ (c + m.ajSum p₀ Y)}
  by_contra hne
  obtain ⟨Y₀, hY₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨V, hV, hVsub⟩ := (isOpen_pi_iff'.1 isOpen_interior) Y₀ hY₀
  have hbox : ∀ Y : Fin n → M, (∀ i, Y i ∈ V i) → Y ∈ Z := fun Y hY =>
    interior_subset (hVsub fun i _ => hY i)
  have hZ : ∀ Y, Y ∈ Z ↔ ∀ w, m.abelJacobi p₀ w - (c + m.ajSum p₀ Y) ∈
      thetaDivisor m.periodMatrix := by
    intro Y; simp [Z, goodPt]
  have key : ∀ s : Finset (Fin n), ∀ Y : Fin n → M, (∀ i ∉ s, Y i ∈ V i) → Y ∈ Z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun Y hY => hbox Y fun i => hY i (Finset.notMem_empty i)
    | @insert a s ha ih =>
      intro Y hY
      rw [hZ]
      intro w
      have hupd : ∀ y ∈ V a, Function.update Y a y ∈ Z := by
        intro y hy
        refine ih _ fun i hi => ?_
        by_cases hia : i = a
        · subst hia; simpa using hy
        · rw [Function.update_of_ne hia]
          exact hY i (by simp [hia, hi])
      set R := m.abelJacobi p₀ w - c - (m.ajSum p₀ Y - m.abelJacobi p₀ (Y a))
      have hsl : ∀ y ∈ V a, m.abelJacobi p₀ y - R ∈ thetaDivisor m.periodMatrix := by
        intro y hy
        have := (hZ _).1 (hupd y hy) w
        rw [ajSum_update] at this
        rw [← thetaDivisor_neg m.isSiegel.1]
        convert this using 1
        simp only [R]
        abel
      have := m.slice_univ_of_open p₀ R (hV a).1 ⟨_, (hV a).2⟩ hsl (Y a)
      rw [← thetaDivisor_neg m.isSiegel.1] at this
      convert this using 1
      simp only [R]
      abel
  obtain ⟨Y₁, hY₁⟩ := m.exists_good p₀ hg p
  have := key Finset.univ Y₁ (fun i hi => absurd (Finset.mem_univ i) hi)
  apply this
  have hc : c + m.ajSum p₀ Y₁ = m.abelJacobi p₀ p + m.ajSum p₀ Y₁ + m.riemannConst₀ p₀ := by
    simp only [c]; abel
  rw [hc]
  exact hY₁

/-- The good `Y` for `p` form an open dense set. -/
theorem isOpen_dense_good (hg : 0 < genus S) (p : M) :
    IsOpen {Y : Fin (genus S - 1) → M |
        m.goodPt p₀ (m.abelJacobi p₀ p + m.riemannConst₀ p₀ + m.ajSum p₀ Y)} ∧
      Dense {Y : Fin (genus S - 1) → M |
        m.goodPt p₀ (m.abelJacobi p₀ p + m.riemannConst₀ p₀ + m.ajSum p₀ Y)} := by
  refine ⟨m.isOpen_good p₀ _, ?_⟩
  have := m.interior_bad_eq_empty p₀ hg p
  rw [interior_eq_empty_iff_dense_compl] at this
  simpa [compl_setOf] using this

/-- Avoiding a closed set with empty interior in one coordinate is open dense. -/
theorem isOpen_dense_avoid {n : ℕ} (i : Fin n) {K : Set M} (hK : IsClosed K)
    (hKi : interior K = ∅) :
    IsOpen {Y : Fin n → M | Y i ∉ K} ∧ Dense {Y : Fin n → M | Y i ∉ K} := by
  refine ⟨?_, ?_⟩
  · have := hK.isOpen_compl.preimage (continuous_apply (A := fun _ : Fin n => M) i)
    exact this
  rw [interior_eq_empty_iff_dense_compl] at hKi
  exact hKi.preimage (isOpenMap_eval i)

/-- Distinct coordinates is open dense. -/
theorem isOpen_dense_ne (S : FiniteHolAtlas M) {n : ℕ} (i j : Fin n) :
    IsOpen {Y : Fin n → M | i = j ∨ Y i ≠ Y j} ∧ Dense {Y : Fin n → M | i = j ∨ Y i ≠ Y j} := by
  classical
  by_cases hij : i = j
  · simp only [hij, true_or, setOf_true]
    exact ⟨isOpen_univ, dense_univ⟩
  simp only [hij, false_or]
  refine ⟨isOpen_ne_fun (continuous_apply i) (continuous_apply j), ?_⟩
  refine dense_iff_inter_open.2 fun U hU ⟨Y₀, hY₀⟩ => ?_
  obtain ⟨V, hV, hVsub⟩ := (isOpen_pi_iff'.1 hU) Y₀ hY₀
  obtain ⟨y, hyV, hyne⟩ := ((infinite_of_isOpen_surface S (hV i).1 ⟨_, (hV i).2⟩).diff
    (Set.finite_singleton (Y₀ j))).nonempty
  refine ⟨Function.update Y₀ i y, hVsub fun a _ => ?_, ?_⟩
  · by_cases ha : a = i
    · subst ha; simpa using hyV
    · rw [Function.update_of_ne ha]; exact (hV a).2
  · simp only [mem_setOf_eq, Function.update_self, Function.update_of_ne (Ne.symm hij)]
    exact hyne

/-- **The generic auxiliary divisor.** -/
theorem exists_generic (hg : 0 < genus S) (p q : M) {r : ℕ} (K : Fin r → Set M)
    (hK : ∀ c, IsClosed (K c)) (hKi : ∀ c, interior (K c) = ∅) :
    ∃ Y : Fin (genus S - 1) → M,
      m.goodPt p₀ (m.abelJacobi p₀ p + m.riemannConst₀ p₀ + m.ajSum p₀ Y) ∧
      m.goodPt p₀ (m.abelJacobi p₀ q + m.riemannConst₀ p₀ + m.ajSum p₀ Y) ∧
      Function.Injective Y ∧ (∀ i c, Y i ∉ K c) ∧ (∀ i, Y i ≠ p) ∧ ∀ i, Y i ≠ q := by
  classical
  set n := genus S - 1
  haveI : BaireSpace (Fin n → M) := BaireSpace.of_t2Space_locallyCompactSpace
  haveI : Nonempty (Fin n → M) := ⟨fun _ => p⟩
  let F : (Bool ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin (r + 2)))) → Set (Fin n → M)
    | Sum.inl true => {Y | m.goodPt p₀ (m.abelJacobi p₀ p + m.riemannConst₀ p₀ + m.ajSum p₀ Y)}
    | Sum.inl false => {Y | m.goodPt p₀ (m.abelJacobi p₀ q + m.riemannConst₀ p₀ + m.ajSum p₀ Y)}
    | Sum.inr (Sum.inl ij) => {Y | ij.1 = ij.2 ∨ Y ij.1 ≠ Y ij.2}
    | Sum.inr (Sum.inr ic) => {Y | Y ic.1 ∉ Matrix.vecCons {p} (Matrix.vecCons {q} K) ic.2}
  have hK' : ∀ c : Fin (r + 2), IsClosed (Matrix.vecCons {p} (Matrix.vecCons {q} K) c : Set M) ∧
      interior (Matrix.vecCons {p} (Matrix.vecCons {q} K) c : Set M) = ∅ := by
    intro c
    refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun c => ?_) c) c
    · exact ⟨isClosed_singleton, interior_singleton_surface S p⟩
    · exact ⟨isClosed_singleton, interior_singleton_surface S q⟩
    · simpa using ⟨hK c, hKi c⟩
  have hF : ∀ a, IsOpen (F a) ∧ Dense (F a) := by
    rintro (b | ij | ic)
    · cases b
      · exact m.isOpen_dense_good p₀ hg q
      · exact m.isOpen_dense_good p₀ hg p
    · exact isOpen_dense_ne S ij.1 ij.2
    · exact isOpen_dense_avoid ic.1 (hK' ic.2).1 (hK' ic.2).2
  obtain ⟨Y, hY⟩ := (dense_iInter_of_isOpen (fun a => (hF a).1) fun a => (hF a).2).nonempty
  rw [mem_iInter] at hY
  refine ⟨Y, hY (Sum.inl true), hY (Sum.inl false), fun i j hij => ?_, fun i c => ?_,
    fun i => ?_, fun i => ?_⟩
  · have := hY (Sum.inr (Sum.inl (i, j)))
    simp only [F, mem_setOf_eq] at this
    exact this.resolve_right (not_not.2 hij)
  · have := hY (Sum.inr (Sum.inr (i, c.succ.succ)))
    simpa [F] using this
  · have := hY (Sum.inr (Sum.inr (i, 0)))
    simpa [F] using this
  · have := hY (Sum.inr (Sum.inr (i, 1)))
    simpa [F] using this

/-- **The zero set of a good `p + Y`**: for `Y` injective and `p ∉ Y`, the zeros of
`θ(AJ(·) − e)` are exactly `p, Y₁, …, Y_{g−1}`, each of order `1`. -/
theorem zeros_eq_of_good (hg : 0 < genus S) (p : M) (Y : Fin (genus S - 1) → M)
    (hY : Function.Injective Y) (hpY : ∀ i, Y i ≠ p) (e : κ → ℂ)
    (he : Jac.mk _ e = m.abelJacobi p₀ p + m.riemannConst₀ p₀ + m.ajSum p₀ Y)
    (hgood : m.goodPt p₀ (Jac.mk _ e)) :
    e ∈ m.goodSet p₀ ∧ (∀ x, x ∈ m.thetaZeros p₀ e ↔ x = p ∨ ∃ i, Y i = x) ∧
      ∀ x, (x = p ∨ ∃ i, Y i = x) → m.thetaPullbackOrderChain p₀ e x = 1 := by
  classical
  have hgs : e ∈ m.goodSet p₀ := hgood
  have hz := m.zeros_of_riemann p₀ hg p Y
  have hx : Jac.mk _ e = m.abelJacobi p₀ p + m.ajSum p₀ Y + m.riemannConst₀ p₀ := by
    rw [he]; abel
  set Z := (finite_thetaZeros (m := m) (p₀ := p₀) e hgs).toFinset
  set T : Finset M := insert p (Finset.univ.image Y)
  have hTZ : T ⊆ Z := by
    intro x hxT
    rw [Set.Finite.mem_toFinset, mem_thetaZeros, hx]
    rcases Finset.mem_insert.1 hxT with rfl | hxY
    · exact hz.1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxY
      exact hz.2 i
  have hTcard : T.card = genus S := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hpY i h), Finset.card_image_of_injective _ hY, Finset.card_univ,
      Fintype.card_fin]
    omega
  have hsum : ∑ x ∈ Z, (m.thetaPullbackOrderChain p₀ e x).toNat = genus S :=
    sum_toNat_order_eq_genus (m := m) (p₀ := p₀) e hgs
  have h1 : ∀ x ∈ Z, 1 ≤ (m.thetaPullbackOrderChain p₀ e x).toNat := fun x hx =>
    one_le_toNat_order hgs ((Set.Finite.mem_toFinset _).1 hx)
  have hsplit : ∑ x ∈ Z, (m.thetaPullbackOrderChain p₀ e x).toNat =
      Z.card + ∑ x ∈ Z, ((m.thetaPullbackOrderChain p₀ e x).toNat - 1) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => by have := h1 x hx; omega
  have hcardle : T.card ≤ Z.card := Finset.card_le_card hTZ
  have hZT : T = Z := Finset.eq_of_subset_of_card_le hTZ (by omega)
  have hzero : ∑ x ∈ Z, ((m.thetaPullbackOrderChain p₀ e x).toNat - 1) = 0 := by omega
  have hmemT : ∀ x, x ∈ T ↔ x = p ∨ ∃ i, Y i = x := by
    intro x; simp [T]
  refine ⟨hgs, fun x => ?_, fun x hxT => ?_⟩
  · rw [← hmemT, hZT]
    exact (Set.Finite.mem_toFinset _).symm
  · have hxZ : x ∈ Z := hZT ▸ (hmemT x).2 hxT
    have h0 := (Finset.sum_eq_zero_iff.1 hzero) x hxZ
    have h1x := h1 x hxZ
    have hval : (m.thetaPullbackOrderChain p₀ e x).toNat = 1 := by omega
    rw [← ENat.coe_toNat (thetaPullbackOrderChain_ne_top e hgs x), hval]
    rfl

end NondegChainMarking

end ArithCoh.Theta
