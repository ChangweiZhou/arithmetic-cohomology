module

public import RequestProject.Theta.Surface.Positivity
public import RequestProject.Theta.Core.Statements
public import RequestProject.Theta.Analytic.Jacobian

/-!
# Riemann's bilinear relations from a symplectic marking (milestone T4)

Let `M` be compact Hausdorff with a finite holomorphic atlas `S`, and `m` a symplectic marking
of `S` by loops indexed by `κ`. Write `Aᵢ, Bᵢ` for the period functionals.

* `SymplecticMarking.aPeriods`, `aPeriods_injective`: a holomorphic form with vanishing
  A-periods is zero (from (β) and the positivity of the area pairing, T3).
* `holForms_finiteDimensional_of_marking`, `genus_le_card`: `genus S ≤ card κ`.
* `isNormalizedPeriodMatrix_unique`, `periodMatrix_eq_of_isNormalized`: uniqueness of `Ω`.
* `IsNormalizedPeriodMatrix.isSymm` (α): `Ω` is symmetric.
* `IsNormalizedPeriodMatrix.im_posDef` (β): `Im Ω` is positive definite, via
  `⟨Σ xⱼωⱼ, Σ xⱼωⱼ⟩ = xᵀ (Im Ω) x` for real `x`.
* `riemannBilinear_of_card`: if `genus S = card κ` then `RiemannBilinear S m`;
  `card_le_genus_of_normalizedBasisExists`, and the equivalences
  `genusEqMarkingCard_iff_normalizedBasisExists`, `genusEqMarkingCard_iff_riemannBilinear`.
* `periodLattice_eq_span_loopPeriods` (γ): the period vectors `(∫_γ ωⱼ)ⱼ` of all closed chart
  loops span exactly `ℤ^κ + Ωℤ^κ`.
-/

@[expose] public noncomputable section

open Set Complex Matrix Module
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

namespace SymplecticMarking

variable (m : SymplecticMarking S κ)

/-- The A-period map `ω ↦ (Aᵢ ω)ᵢ`. -/
def aPeriods : holForms S →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun i => m.A i

@[simp] theorem aPeriods_apply (f : holForms S) (i : κ) : m.aPeriods f i = m.A i f := rfl

theorem inner_eq_AB (P : ChartPartition S) (f g : holForms S) :
    formInner S P f g =
      (I / 2) * ∑ i, (m.A i f * conj (m.B i g) - m.B i f * conj (m.A i g)) :=
  m.inner_eq P f g

theorem formInner_self_eq_zero_of_A (P : ChartPartition S) {f : holForms S}
    (h : ∀ i, m.A i f = 0) : formInner S P f f = 0 := by
  rw [m.inner_eq_AB P f f]
  simp [h]

/-- A holomorphic form with vanishing A-periods is zero. -/
theorem aPeriods_injective [CompactSpace M] [T2Space M] : Function.Injective m.aPeriods := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  obtain ⟨P⟩ := exists_chartPartition S
  exact eq_zero_of_formInner_self_eq_zero S P
    (m.formInner_self_eq_zero_of_A P fun i => congrFun hf i)

/-- A marked compact surface has finite-dimensional holomorphic forms. -/
theorem holForms_finiteDimensional [CompactSpace M] [T2Space M] (m : SymplecticMarking S κ) :
    FiniteDimensional ℂ (holForms S) :=
  Module.Finite.of_injective m.aPeriods m.aPeriods_injective

/-- `genus S ≤ card κ`. -/
theorem genus_le_card [CompactSpace M] [T2Space M] (m : SymplecticMarking S κ) :
    genus S ≤ Fintype.card κ := by
  rw [genus, ← Module.finrank_fintype_fun_eq_card (R := ℂ)]
  exact LinearMap.finrank_le_finrank_of_injective m.aPeriods_injective

end SymplecticMarking

variable (S)

theorem isNormalizedPeriodMatrix_unique [CompactSpace M] [T2Space M]
    (m : SymplecticMarking S κ) {Ω Ω' : Matrix κ κ ℂ} (h : IsNormalizedPeriodMatrix S m Ω)
    (h' : IsNormalizedPeriodMatrix S m Ω') : Ω = Ω' := by
  obtain ⟨f, hfA, hfB⟩ := h
  obtain ⟨f', hf'A, hf'B⟩ := h'
  have hff : ∀ j, f j = f' j := fun j =>
    m.aPeriods_injective (funext fun i => by simp [hfA, hf'A])
  ext i j
  rw [hfB, hf'B, hff]

/-- **Uniqueness**: the period matrix is the normalised one whenever that exists. -/
theorem periodMatrix_eq_of_isNormalized [CompactSpace M] [T2Space M]
    (m : SymplecticMarking S κ) {Ω : Matrix κ κ ℂ} (h : IsNormalizedPeriodMatrix S m Ω) :
    periodMatrix S m = Ω :=
  isNormalizedPeriodMatrix_unique S m (periodMatrix_spec S m ⟨Ω, h⟩) h

variable {S}

/-- **(α) Symmetry** of the normalised period matrix. -/
theorem IsNormalizedPeriodMatrix.isSymm {m : SymplecticMarking S κ} {Ω : Matrix κ κ ℂ}
    (h : IsNormalizedPeriodMatrix S m Ω) : Ω.IsSymm := by
  obtain ⟨f, hA, hB⟩ := h
  refine Matrix.IsSymm.ext fun i j => ?_
  have key := m.holo_alt' (f i) (f j)
  simp only [hA, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  rw [hB j i, hB i j]
  exact (sub_eq_zero.1 key).symm

theorem I_half_sum_eq (x : κ → ℝ) (w : κ → ℂ) :
    (I / 2) * ∑ i, ((x i : ℂ) * conj (w i) - w i * conj (x i : ℂ)) =
      ((∑ i, x i * (w i).im : ℝ) : ℂ) := by
  have hterm : ∀ i, (x i : ℂ) * conj (w i) - w i * conj (x i : ℂ) =
      -(2 * ((x i : ℂ) * ((w i).im : ℂ))) * I := by
    intro i
    rw [Complex.conj_ofReal]
    have := Complex.sub_conj (w i)
    calc (x i : ℂ) * conj (w i) - w i * x i = -(x i) * (w i - conj (w i)) := by ring
      _ = _ := by rw [this]; push_cast; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  push_cast
  linear_combination (-(∑ i, (x i : ℂ) * ((w i).im : ℂ))) * Complex.I_sq

/-- **(β) Positivity**: `Im Ω` is positive definite. -/
theorem IsNormalizedPeriodMatrix.im_posDef [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} {Ω : Matrix κ κ ℂ} (h : IsNormalizedPeriodMatrix S m Ω) :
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
  have key := m.inner_eq_AB P ω ω
  rw [formInner_self] at key
  simp only [hAω, hBω] at key
  rw [I_half_sum_eq, Complex.ofReal_inj] at key
  rw [key] at hpos
  convert hpos using 1
  simp only [star_trivial, dotProduct, mulVec, Matrix.map_apply, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem IsNormalizedPeriodMatrix.isSiegel [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} {Ω : Matrix κ κ ℂ} (h : IsNormalizedPeriodMatrix S m Ω) :
    IsSiegel Ω :=
  ⟨h.isSymm, h.im_posDef⟩

/-- `RiemannBilinear` follows from the existence of a normalised basis. -/
theorem riemannBilinear_of_normalizedBasisExists [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} (h : NormalizedBasisExists S m) : RiemannBilinear S m :=
  ⟨h, (periodMatrix_spec S m h).isSiegel⟩

/-- If `genus S = card κ`, the A-periods are an isomorphism and a normalised basis exists. -/
theorem normalizedBasisExists_of_card [CompactSpace M] [T2Space M]
    (m : SymplecticMarking S κ) (h : genus S = Fintype.card κ) : NormalizedBasisExists S m := by
  haveI := m.holForms_finiteDimensional
  have hsurj : Function.Surjective m.aPeriods :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card]; exact h)).1 m.aPeriods_injective
  choose f hf using fun j : κ => hsurj (Pi.single j 1)
  refine ⟨fun i j => m.B i (f j), f, fun i j => ?_, fun i j => rfl⟩
  have := congrFun (hf j) i
  rw [SymplecticMarking.aPeriods_apply] at this
  rw [this, Pi.single_apply]

/-- **Riemann's bilinear relations** given `genus S = card κ`. -/
theorem riemannBilinear_of_card [CompactSpace M] [T2Space M] (m : SymplecticMarking S κ)
    (h : genus S = Fintype.card κ) : RiemannBilinear S m :=
  riemannBilinear_of_normalizedBasisExists (normalizedBasisExists_of_card m h)

/-- A normalised basis is linearly independent, so `card κ ≤ genus S`. -/
theorem card_le_genus_of_normalizedBasisExists [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} (h : NormalizedBasisExists S m) : Fintype.card κ ≤ genus S := by
  haveI := m.holForms_finiteDimensional
  obtain ⟨Ω, f, hA, -⟩ := h
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (m.A i) hc
    simpa [map_sum, hA] using this
  exact hli.fintype_card_le_finrank

theorem genusEqMarkingCard_iff_normalizedBasisExists [CompactSpace M] [T2Space M]
    (m : SymplecticMarking S κ) : GenusEqMarkingCard S m ↔ NormalizedBasisExists S m :=
  ⟨normalizedBasisExists_of_card m, fun h =>
    le_antisymm m.genus_le_card (card_le_genus_of_normalizedBasisExists h)⟩

theorem genusEqMarkingCard_iff_riemannBilinear [CompactSpace M] [T2Space M]
    (m : SymplecticMarking S κ) : GenusEqMarkingCard S m ↔ RiemannBilinear S m :=
  (genusEqMarkingCard_iff_normalizedBasisExists m).trans
    ⟨riemannBilinear_of_normalizedBasisExists, fun h => h.1⟩

/-- The period vector `(∫_γ ωⱼ)ⱼ` of a closed chart loop in the basis `ω`. -/
def loopPeriodVec (f : κ → holForms S) (γ : ChartLoop S) : κ → ℂ :=
  fun j => chainIntegral S γ (f j)

/-- **(γ) The period lattice is the lattice of loop periods.** For an A-normalised basis `ω`
with period matrix `Ω`, the `ℤ`-span of the period vectors of all closed chart loops is
`ℤ^κ + Ωℤ^κ`. -/
theorem periodLattice_eq_span_loopPeriods (m : SymplecticMarking S κ) {Ω : Matrix κ κ ℂ}
    {f : κ → holForms S} (hA : ∀ i j, m.A i (f j) = if i = j then 1 else 0)
    (hB : ∀ i j, Ω i j = m.B i (f j)) :
    periodLattice Ω = Submodule.span ℤ (range (loopPeriodVec f)) := by
  have hsymm : Ω.IsSymm := IsNormalizedPeriodMatrix.isSymm ⟨f, hA, hB⟩
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    rcases x with i | i
    · refine Submodule.subset_span ⟨(m.a i).toChartLoop, funext fun j => ?_⟩
      change m.A i (f j) = _
      rw [hA]
      by_cases hij : i = j
      · subst hij; simp [periodGen]
      · simp [periodGen, Pi.single_apply, hij, Ne.symm hij]
    · refine Submodule.subset_span ⟨(m.b i).toChartLoop, funext fun j => ?_⟩
      change m.B i (f j) = Ω j i
      rw [← hB, hsymm.apply]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨γ, rfl⟩
    obtain ⟨mm, nn, hγ⟩ := m.generates γ
    rw [SetLike.mem_coe, mem_periodLattice_iff]
    refine ⟨mm, nn, funext fun j => ?_⟩
    change chainIntegral S γ (f j) = _
    rw [hγ]
    change ∑ i, ((mm i : ℂ) * m.A i (f j) + (nn i : ℂ) * m.B i (f j)) = _
    simp only [hA, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Pi.add_apply, intVec, mulVec, dotProduct, ← hB]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hsymm.apply j i]; ring

end ArithCoh.Theta
