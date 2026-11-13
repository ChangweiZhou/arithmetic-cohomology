module

public import RequestProject.Theta.Surface.MarkingChainNondeg
public import RequestProject.Theta.Surface.AbelJacobi
public import RequestProject.Theta.Analytic.ThetaMetric

/-!
# Riemann's bilinear relations and the Abel–Jacobi map for chain markings

The proofs of `Bilinear.lean` and `AbelJacobi.lean` use only the chain data (α), (β), (γ) of a
symplectic marking. They are repeated here for `ChainMarking`, so the non-degenerate chain
marking built on `X_σ` (`nonempty_nondegChainMarking_xSigma`) gives a Siegel period matrix and a
Jacobian.

* `ChainMarking.IsNormalizedPeriodMatrix.isSymm`, `.im_posDef`, `.isSiegel`;
* `NondegChainMarking.normalizedBasisExists`, **`NondegChainMarking.isSiegel`**;
* `ChainMarking.loopPeriodVec_mem_periodLattice` (from (γ));
* `NondegChainMarking.abelJacobi m p₀ : M → Jac Ω`, `abelJacobi_eq` (any chain),
  `abelJacobi_self` (`AJ(p₀) = 0`), **`abelJacobi_change_base`**
  (`AJ_{p₁}(p) = AJ_{p₀}(p) − AJ_{p₀}(p₁)`).
-/

@[expose] public noncomputable section

open Set Complex Matrix Module
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

namespace ChainMarking

theorem holo_alt' (m : ChainMarking S κ) (f g : holForms S) :
    ∑ i, (m.A i f * m.B i g - m.B i f * m.A i g) = 0 :=
  m.holo_alt f g

/-- **(α) Symmetry** of the normalised period matrix of a chain marking. -/
theorem IsNormalizedPeriodMatrix.isSymm {m : ChainMarking S κ} {Ω : Matrix κ κ ℂ}
    (h : IsNormalizedPeriodMatrix S m Ω) : Ω.IsSymm := by
  obtain ⟨f, hA, hB⟩ := h
  refine Matrix.IsSymm.ext fun i j => ?_
  have key := m.holo_alt' (f i) (f j)
  simp only [hA, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  rw [hB j i, hB i j]
  exact (sub_eq_zero.1 key).symm

/-- **(β) Positivity**: `Im Ω` is positive definite. -/
theorem IsNormalizedPeriodMatrix.im_posDef [CompactSpace M] [T2Space M]
    {m : ChainMarking S κ} {Ω : Matrix κ κ ℂ} (h : IsNormalizedPeriodMatrix S m Ω) :
    (Ω.map Complex.im).PosDef := by
  have hsymm := h.isSymm
  obtain ⟨f, hA, hB⟩ := h
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change (Ω.map Complex.im)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hsymm.eq]
  set ω : holForms S := ∑ j, (x j : ℂ) • f j
  have hAω : ∀ i, m.A i ω = x i := by
    intro i
    simp [ω, map_sum, hA]
  have hBω : ∀ i, m.B i ω = ∑ j, Ω i j * x j := by
    intro i
    simp [ω, map_sum, hB, mul_comm]
  have hω : ω ≠ 0 := by
    intro h0
    apply hx
    funext i
    have := hAω i
    rw [h0, map_zero] at this
    exact_mod_cast this.symm
  obtain ⟨P⟩ := exists_chartPartition S
  have hpos := formInnerSelfReal_pos S P hω
  have key : formInner S P ω ω =
      (I / 2) * ∑ i, (m.A i ω * conj (m.B i ω) - m.B i ω * conj (m.A i ω)) := m.inner_eq P ω ω
  rw [formInner_self] at key
  simp only [hAω, hBω] at key
  rw [I_half_sum_eq, Complex.ofReal_inj] at key
  rw [key] at hpos
  convert hpos using 1
  simp only [star_trivial, dotProduct, mulVec, Matrix.map_apply, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem IsNormalizedPeriodMatrix.isSiegel [CompactSpace M] [T2Space M]
    {m : ChainMarking S κ} {Ω : Matrix κ κ ℂ} (h : IsNormalizedPeriodMatrix S m Ω) :
    IsSiegel Ω :=
  ⟨h.isSymm, h.im_posDef⟩

/-- The period vector `(∫_γ ωⱼ)ⱼ` of a closed chart loop lies in the period lattice (by (γ)). -/
theorem loopPeriodVec_mem_periodLattice (m : ChainMarking S κ) {Ω : Matrix κ κ ℂ}
    {f : κ → holForms S} (hA : ∀ i j, m.A i (f j) = if i = j then 1 else 0)
    (hB : ∀ i j, Ω i j = m.B i (f j)) (γ : ChartLoop S) :
    loopPeriodVec f γ ∈ periodLattice Ω := by
  have hsymm : Ω.IsSymm := IsNormalizedPeriodMatrix.isSymm ⟨f, hA, hB⟩
  obtain ⟨mm, nn, hγ⟩ := m.generates γ
  rw [mem_periodLattice_iff]
  refine ⟨mm, nn, funext fun j => ?_⟩
  change chainIntegral S γ (f j) = _
  rw [hγ]
  change ∑ i, ((mm i : ℂ) * m.A i (f j) + (nn i : ℂ) * m.B i (f j)) = _
  simp only [hA, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Pi.add_apply, intVec, mulVec, dotProduct, ← hB]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hsymm.apply j i]; ring

end ChainMarking

namespace NondegChainMarking

variable [CompactSpace M] [T2Space M]

/-- A non-degenerate chain marking has an A-normalised basis. -/
theorem normalizedBasisExists (m : NondegChainMarking S κ) :
    ChainMarking.NormalizedBasisExists S m.toChainMarking := by
  choose f hf using fun j : κ => m.aPeriods_surjective (Pi.single j 1)
  refine ⟨fun i j => m.toChainMarking.B i (f j), f, fun i j => ?_, fun i j => rfl⟩
  have := congrFun (hf j) i
  rw [ChainMarking.aPeriods_apply] at this
  rw [this, Pi.single_apply]

/-- The period matrix of the marking. -/
abbrev periodMatrix (m : NondegChainMarking S κ) : Matrix κ κ ℂ :=
  ChainMarking.periodMatrix S m.toChainMarking

/-- **Riemann's bilinear relations** for a non-degenerate chain marking: the period matrix is in
the Siegel upper half space. -/
theorem isSiegel (m : NondegChainMarking S κ) : IsSiegel m.periodMatrix :=
  (ChainMarking.periodMatrix_spec S _ m.normalizedBasisExists).isSiegel

/-- The A-normalised basis `ω₁, …, ω_g`. -/
def normalizedBasis (m : NondegChainMarking S κ) : κ → holForms S :=
  (ChainMarking.periodMatrix_spec S _ m.normalizedBasisExists).choose

theorem normalizedBasis_spec (m : NondegChainMarking S κ) :
    (∀ i j, m.toChainMarking.A i (m.normalizedBasis j) = if i = j then 1 else 0) ∧
      ∀ i j, m.periodMatrix i j = m.toChainMarking.B i (m.normalizedBasis j) :=
  (ChainMarking.periodMatrix_spec S _ m.normalizedBasisExists).choose_spec

theorem abelJacobiVec_sub_mem (m : NondegChainMarking S κ) {n₁ n₂ : ℕ} (C₁ : ChartChain S n₁)
    (C₂ : ChartChain S n₂) (hs : C₁.start = C₂.start) (hf : C₁.finish = C₂.finish) :
    abelJacobiVec m.normalizedBasis C₁ - abelJacobiVec m.normalizedBasis C₂ ∈
      periodLattice m.periodMatrix := by
  obtain ⟨k, L, hLs, hLf, hLi⟩ := exists_chain_sub n₂ C₂ C₁ hf
  set γ : ChartLoop S := ⟨k, L, hLf.trans (hs.symm.trans hLs.symm)⟩
  have : abelJacobiVec m.normalizedBasis C₁ - abelJacobiVec m.normalizedBasis C₂ =
      loopPeriodVec m.normalizedBasis γ := by
    funext j
    simp only [Pi.sub_apply, abelJacobiVec, loopPeriodVec, chainIntegral, γ]
    exact (hLi _).symm
  rw [this]
  exact m.toChainMarking.loopPeriodVec_mem_periodLattice m.normalizedBasis_spec.1
    m.normalizedBasis_spec.2 γ

variable [PreconnectedSpace M]

/-- **The Abel–Jacobi map** `p ↦ [(∫_{p₀}^{p} ωⱼ)ⱼ] ∈ Jac Ω` of a non-degenerate chain marking. -/
def abelJacobi (m : NondegChainMarking S κ) (p₀ p : M) : Jac m.periodMatrix :=
  Jac.mk _ (abelJacobiVec m.normalizedBasis (exists_chartChain (S := S) p₀ p).choose_spec.choose)

/-- The Abel–Jacobi map can be computed along any chain. -/
theorem abelJacobi_eq (m : NondegChainMarking S κ) (p₀ : M) {n : ℕ} (C : ChartChain S n)
    (hs : C.start = p₀) :
    m.abelJacobi p₀ C.finish = Jac.mk _ (abelJacobiVec m.normalizedBasis C) := by
  have hspec := (exists_chartChain (S := S) p₀ C.finish).choose_spec.choose_spec
  rw [abelJacobi, Jac.mk_eq_mk_iff]
  exact m.abelJacobiVec_sub_mem _ C (hspec.1.trans hs.symm) hspec.2

/-- **Change of base point**: `AJ_{p₁}(p) = AJ_{p₀}(p) − AJ_{p₀}(p₁)`. -/
theorem abelJacobi_change_base (m : NondegChainMarking S κ) (p₀ p₁ p : M) :
    m.abelJacobi p₁ p = m.abelJacobi p₀ p - m.abelJacobi p₀ p₁ := by
  obtain ⟨n₀, C₀, hs₀, hf₀⟩ := exists_chartChain (S := S) p₀ p
  obtain ⟨n₁, C₁, hs₁, hf₁⟩ := exists_chartChain (S := S) p₁ p
  obtain ⟨k, L, hLs, hLf, hLi⟩ := exists_chain_sub n₁ C₁ C₀ (hf₀.trans hf₁.symm)
  have h0 := m.abelJacobi_eq p₀ C₀ hs₀
  have h1 := m.abelJacobi_eq p₁ C₁ hs₁
  have hL := m.abelJacobi_eq p₀ L (hLs.trans hs₀)
  rw [hf₀] at h0
  rw [hf₁] at h1
  rw [hLf, hs₁] at hL
  rw [h0, h1, hL, ← map_sub]
  congr 1
  funext j
  simp only [Pi.sub_apply, abelJacobiVec]
  change chartChainIntegral S C₁ (m.normalizedBasis j) =
    chartChainIntegral S C₀ (m.normalizedBasis j) - chartChainIntegral S L (m.normalizedBasis j)
  have := hLi (holFormToDifferential S (m.normalizedBasis j))
  change chartChainIntegral S L (m.normalizedBasis j) =
    chartChainIntegral S C₀ (m.normalizedBasis j) - chartChainIntegral S C₁ (m.normalizedBasis j)
    at this
  rw [this]
  ring

/-- `AJ_{p₀}(p₀) = 0`. -/
theorem abelJacobi_self (m : NondegChainMarking S κ) (p₀ : M) : m.abelJacobi p₀ p₀ = 0 := by
  have h := m.abelJacobi_change_base p₀ p₀ p₀
  have h2 : m.abelJacobi p₀ p₀ - m.abelJacobi p₀ p₀ = 0 := sub_self _
  rw [← h] at h2
  exact h2

end NondegChainMarking

end ArithCoh.Theta
