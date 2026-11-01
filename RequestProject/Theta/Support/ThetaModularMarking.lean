module

public import RequestProject.Theta.Surface.FaltingsThetaPic

/-!
# Change of non-degenerate chain marking (marking independence of `‖θ‖`, layer M)

For two non-degenerate chain markings `m, m'` of the same surface, with normalised bases
`ω = m.normalizedBasis`, `ω' = m'.normalizedBasis` and period matrices `Ω, Ω'`:

* `changeMat m m'` (`L j i = Aᵢ(ω'ⱼ)`), **`normalizedBasis_eq_sum`**: `ω'ⱼ = Σᵢ L j i • ωᵢ`;
* `changeMat_mul`: `changeMat m' m * changeMat m m' = 1`;
* `periodVec_change`: for every linear functional `φ`, `(φ ω'ⱼ)ⱼ = L *ᵥ (φ ωᵢ)ᵢ`, hence
  `abelJacobiVec_change`, `loopPeriodVec_change`;
* **`mulVec_mem_periodLattice_change`**: `L` maps `ℤ^g + Ωℤ^g` into `ℤ^g + Ω'ℤ^g`;
* **`imMat_change`**: `Im Ω' = L (Im Ω) Lᴴ` (both are the Gram matrix of the Hodge inner product
  on the respective normalised bases);
* `jacMap`: the induced map `Jac Ω → Jac Ω'`, and **`abelJacobi_change`**:
  `AJ_{m'} = jacMap ∘ AJ_m`.

No symplectic matrix has to be written down: the change is controlled by `L` alone.
-/

@[expose] public noncomputable section

open Set Complex Matrix

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

universe u w

/-! ### The map of Jacobians induced by a lattice-preserving matrix -/

section JacMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The map `Jac Ω → Jac Ω'` induced by `z ↦ L z`, when `L` maps the period lattice of `Ω` into
that of `Ω'`. -/
def jacMap (Ω Ω' L : Matrix ι ι ℂ) (hL : ∀ v ∈ periodLattice Ω, L *ᵥ v ∈ periodLattice Ω') :
    Jac Ω →+ Jac Ω' :=
  QuotientAddGroup.map _ _ (Matrix.mulVecLin L).toAddMonoidHom fun v hv => hL v hv

@[simp] theorem jacMap_mk (Ω Ω' L : Matrix ι ι ℂ)
    (hL : ∀ v ∈ periodLattice Ω, L *ᵥ v ∈ periodLattice Ω') (z : ι → ℂ) :
    jacMap Ω Ω' L hL (Jac.mk Ω z) = Jac.mk Ω' (L *ᵥ z) :=
  rfl

theorem jacMap_comp (Ω Ω' L L' : Matrix ι ι ℂ)
    (hL : ∀ v ∈ periodLattice Ω, L *ᵥ v ∈ periodLattice Ω')
    (hL' : ∀ v ∈ periodLattice Ω', L' *ᵥ v ∈ periodLattice Ω) (hLL : L' * L = 1) (x : Jac Ω) :
    jacMap Ω' Ω L' hL' (jacMap Ω Ω' L hL x) = x := by
  obtain ⟨z, rfl⟩ := Jac.mk_surjective Ω x
  rw [jacMap_mk, jacMap_mk, mulVec_mulVec, hLL, one_mulVec]

end JacMap

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M]

namespace NondegChainMarking

/-- The change-of-marking matrix `L j i = Aᵢ(ω'ⱼ)`. -/
def changeMat (m m' : NondegChainMarking S κ) : Matrix κ κ ℂ :=
  Matrix.of fun j i => m.toChainMarking.A i (m'.normalizedBasis j)

theorem changeMat_apply (m m' : NondegChainMarking S κ) (j i : κ) :
    changeMat m m' j i = m.toChainMarking.A i (m'.normalizedBasis j) := rfl

theorem A_normalizedBasis (m : NondegChainMarking S κ) (i j : κ) :
    m.toChainMarking.A i (m.normalizedBasis j) = if i = j then 1 else 0 :=
  m.normalizedBasis_spec.1 i j

theorem B_normalizedBasis (m : NondegChainMarking S κ) (i j : κ) :
    m.toChainMarking.B i (m.normalizedBasis j) = m.periodMatrix i j :=
  (m.normalizedBasis_spec.2 i j).symm

/-- `ω'ⱼ = Σᵢ L j i • ωᵢ`. -/
theorem normalizedBasis_eq_sum (m m' : NondegChainMarking S κ) (j : κ) :
    m'.normalizedBasis j = ∑ i, changeMat m m' j i • m.normalizedBasis i := by
  apply m.toChainMarking.aPeriods_injective
  funext k
  simp only [ChainMarking.aPeriods_apply, map_sum, map_smul, A_normalizedBasis, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, changeMat_apply]

theorem changeMat_mul (m m' : NondegChainMarking S κ) :
    changeMat m' m * changeMat m m' = 1 := by
  ext j l
  have h := congrArg (m.toChainMarking.A l) (normalizedBasis_eq_sum m' m j)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [A_normalizedBasis] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold changeMat at h ⊢
  simp only [Matrix.of_apply] at h ⊢
  rw [← h]
  rcases eq_or_ne j l with rfl | hjl
  · simp
  · rw [if_neg (Ne.symm hjl), if_neg hjl]

/-- For every linear functional `φ`, `(φ ω'ⱼ)ⱼ = L *ᵥ (φ ωᵢ)ᵢ`. -/
theorem periodVec_change (m m' : NondegChainMarking S κ) (φ : holForms S →ₗ[ℂ] ℂ) :
    (fun j => φ (m'.normalizedBasis j)) =
      changeMat m m' *ᵥ fun i => φ (m.normalizedBasis i) := by
  funext j
  rw [normalizedBasis_eq_sum m m' j]
  simp only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct]

theorem loopPeriodVec_change (m m' : NondegChainMarking S κ) (γ : ChartLoop S) :
    loopPeriodVec m'.normalizedBasis γ = changeMat m m' *ᵥ loopPeriodVec m.normalizedBasis γ :=
  periodVec_change m m' (chainIntegral S γ)

theorem abelJacobiVec_change (m m' : NondegChainMarking S κ) {n : ℕ} (C : ChartChain S n) :
    abelJacobiVec m'.normalizedBasis C = changeMat m m' *ᵥ abelJacobiVec m.normalizedBasis C :=
  periodVec_change m m' (chartChainIntegral S C)

theorem periodMatrix_isSymm (m : NondegChainMarking S κ) : m.periodMatrix.IsSymm :=
  m.isSiegel.1

/-- The generators of the period lattice are loop periods. -/
theorem periodGen_eq_loopPeriodVec (m : NondegChainMarking S κ) (x : κ ⊕ κ) :
    ∃ γ : ChartLoop S, periodGen m.periodMatrix x = loopPeriodVec m.normalizedBasis γ := by
  rcases x with i | j
  · refine ⟨m.toChainMarking.a i, funext fun k => ?_⟩
    simp only [periodGen, loopPeriodVec]
    rw [show chainIntegral S (m.toChainMarking.a i) (m.normalizedBasis k) =
      m.toChainMarking.A i (m.normalizedBasis k) from rfl, A_normalizedBasis]
    simp only [Pi.single_apply, eq_comm]
  · refine ⟨m.toChainMarking.b j, funext fun k => ?_⟩
    simp only [periodGen, loopPeriodVec]
    rw [show chainIntegral S (m.toChainMarking.b j) (m.normalizedBasis k) =
      m.toChainMarking.B j (m.normalizedBasis k) from rfl]
    rw [B_normalizedBasis, m.periodMatrix_isSymm.apply j k]

theorem loopPeriodVec_mem (m : NondegChainMarking S κ) (γ : ChartLoop S) :
    loopPeriodVec m.normalizedBasis γ ∈ periodLattice m.periodMatrix :=
  m.toChainMarking.loopPeriodVec_mem_periodLattice m.normalizedBasis_spec.1
    m.normalizedBasis_spec.2 γ

/-- **`L` maps the period lattice of `m` into that of `m'`.** -/
theorem mulVec_mem_periodLattice_change (m m' : NondegChainMarking S κ) (v : κ → ℂ)
    (hv : v ∈ periodLattice m.periodMatrix) :
    changeMat m m' *ᵥ v ∈ periodLattice m'.periodMatrix := by
  rw [periodLattice] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨γ, hγ⟩ := periodGen_eq_loopPeriodVec m y
    rw [hγ, ← loopPeriodVec_change]
    exact loopPeriodVec_mem m' γ
  | zero => rw [mulVec_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : changeMat m m' *ᵥ (a • x) = a • (changeMat m m' *ᵥ x) :=
      map_zsmul (Matrix.mulVecLin (changeMat m m')).toAddMonoidHom a x
    rw [this]
    exact Submodule.smul_mem _ a hx

/-- `Im Ω` as a complex matrix. -/
abbrev imMatC (Ω : Matrix κ κ ℂ) : Matrix κ κ ℂ := (imMat Ω).map ((↑) : ℝ → ℂ)

/-- The Hodge inner product of the normalised basis is `Im Ω`, computed in the bilinear-relation
form of the marking `m` (for an arbitrary family `ω'ⱼ = Σ L j a ωₐ`). -/
theorem inner_formula (m : NondegChainMarking S κ) (L : Matrix κ κ ℂ) (j k : κ) :
    (I / 2) * ∑ i, (m.toChainMarking.A i (∑ a, L j a • m.normalizedBasis a) *
        (starRingEnd ℂ) (m.toChainMarking.B i (∑ a, L k a • m.normalizedBasis a)) -
      m.toChainMarking.B i (∑ a, L j a • m.normalizedBasis a) *
        (starRingEnd ℂ) (m.toChainMarking.A i (∑ a, L k a • m.normalizedBasis a))) =
      (L * imMatC m.periodMatrix * Lᴴ) j k := by
  have hsym := m.periodMatrix_isSymm
  have hA : ∀ i j', m.toChainMarking.A i (∑ a, L j' a • m.normalizedBasis a) = L j' i := by
    intro i j'
    simp [map_sum, A_normalizedBasis]
  have hB : ∀ i j', m.toChainMarking.B i (∑ a, L j' a • m.normalizedBasis a) =
      ∑ a, L j' a * m.periodMatrix i a := by
    intro i j'
    simp [map_sum, B_normalizedBasis]
  simp only [hA, hB]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.map_apply,
    Finset.sum_mul, map_sum, map_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i a => I / 2 * (L j a * m.periodMatrix i a * (starRingEnd ℂ) (L k i)))]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsym.apply a b]
  set w := m.periodMatrix a b
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (re_add_im w).symm
  have hcw : (starRingEnd ℂ) w = (w.re : ℂ) - (w.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hcw]
  linear_combination (-(I / 2) * L j b * (starRingEnd ℂ) (L k a)) * hw +
    (-(L j b) * (starRingEnd ℂ) (L k a) * (w.im : ℂ)) * I_sq

theorem formInner_sum (m : NondegChainMarking S κ) (P : ChartPartition S) (L : Matrix κ κ ℂ)
    (j k : κ) :
    formInner S P (∑ a, L j a • m.normalizedBasis a) (∑ b, L k b • m.normalizedBasis b) =
      (L * imMatC m.periodMatrix * Lᴴ) j k := by
  rw [m.toChainMarking.inner_eq P]
  exact inner_formula m L j k

/-- **`Im Ω' = L (Im Ω) Lᴴ`.** -/
theorem imMat_change (m m' : NondegChainMarking S κ) :
    imMatC m'.periodMatrix = changeMat m m' * imMatC m.periodMatrix * (changeMat m m')ᴴ := by
  obtain ⟨P⟩ := exists_chartPartition S
  ext j k
  have e1 := formInner_sum m' P 1 j k
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at e1
  have e2 := formInner_sum m P (changeMat m m') j k
  rw [← normalizedBasis_eq_sum m m' j, ← normalizedBasis_eq_sum m m' k] at e2
  rw [← e1, e2]

/-- The induced map of Jacobians. -/
def changeJac (m m' : NondegChainMarking S κ) : Jac m.periodMatrix →+ Jac m'.periodMatrix :=
  jacMap _ _ (changeMat m m') (mulVec_mem_periodLattice_change m m')

theorem changeJac_mk (m m' : NondegChainMarking S κ) (z : κ → ℂ) :
    changeJac m m' (Jac.mk _ z) = Jac.mk _ (changeMat m m' *ᵥ z) := rfl

theorem changeJac_changeJac (m m' : NondegChainMarking S κ) (x : Jac m.periodMatrix) :
    changeJac m' m (changeJac m m' x) = x :=
  jacMap_comp _ _ _ _ _ _ (changeMat_mul m m') x

variable [PreconnectedSpace M]

/-- **`AJ_{m'} = changeJac ∘ AJ_m`.** -/
theorem abelJacobi_change (m m' : NondegChainMarking S κ) (p₀ p : M) :
    m'.abelJacobi p₀ p = changeJac m m' (m.abelJacobi p₀ p) := by
  obtain ⟨n, C, hs, hf⟩ := exists_chartChain (S := S) p₀ p
  rw [← hf, m'.abelJacobi_eq p₀ C hs, m.abelJacobi_eq p₀ C hs, changeJac_mk,
    abelJacobiVec_change m m' C]

theorem ajSum_change (m m' : NondegChainMarking S κ) (p₀ : M) {n : ℕ} (P : Fin n → M) :
    m'.ajSum p₀ P = changeJac m m' (m.ajSum p₀ P) := by
  simp only [ajSum, map_sum, abelJacobi_change m m']

end NondegChainMarking

end ArithCoh.Theta
