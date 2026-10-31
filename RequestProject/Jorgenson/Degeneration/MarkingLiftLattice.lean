module

public import RequestProject.Jorgenson.Degeneration.MarkingLift
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1LatticeQPrim

/-!
# (γ′) for a general fibre: lattice periods from an Abel–Jacobi map modulo the period lattice

On the `n`-th plumbed fibre (any genus), let `Λ_n = fayLat n = {p + q Ω | p, q ∈ ℤ^{ι ⊕ Unit}}`
(`Ω = fayΩ n`). By pair 0's general `chain_mem_of_qprim`, (γ′) `LatticePeriods n` follows from
an **Abel–Jacobi map modulo `Λ_n`** (`AbelJacobiMod n`): a function
`Φ : Fiber → (ι ⊕ Unit → ℂ) ⧸ Λ_n` which, in every chart of the fibre atlas, is a primitive
modulo `Λ_n` of the coefficients of Codex's forms (`latticePeriods_of_abelJacobiMod`).

The A- and B-period vectors of Codex's chains lie in `Λ_n` (`fayLat_A`, `fayLat_B`), as needed
for the construction of `Φ` (exterior part from the Fay forms on the exterior of the level,
neck part from the neck primitive plus `A_{g+1} log z / 2πi`).
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.MarkingLift

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.Degeneration.PairZero.Lattice ArithCoh.Jorgenson.Degeneration.PairTower

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)

/-- `(p, q) ↦ p + q Ω` for Codex's period matrix of the `n`-th fibre. -/
def fayLatHom (n : ℕ) : ((ι ⊕ Unit → ℤ) × (ι ⊕ Unit → ℤ)) →+ (ι ⊕ Unit → ℂ) where
  toFun pq j := (pq.1 j : ℂ) + ∑ i, (pq.2 i : ℂ) * fayΩ hcharts he₁ he₂ N D n i j
  map_zero' := by funext j; simp
  map_add' x y := by
    funext j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib]
    ring

/-- **The period lattice** `ℤ^{g+1} + ℤ^{g+1} Ω` of Codex's forms on the `n`-th fibre. -/
def fayLat (n : ℕ) : AddSubgroup (ι ⊕ Unit → ℂ) := (fayLatHom hcharts he₁ he₂ N D n).range

theorem fayLat_A (n : ℕ) (i : ι ⊕ Unit) :
    (fun j => (N.aCycles hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n i).integral
      (fayForm hcharts he₁ he₂ N n j)) ∈ fayLat hcharts he₁ he₂ N D n := by
  refine ⟨(fun k => if k = i then 1 else 0, 0), funext fun j => ?_⟩
  simp only [fayLatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, Int.cast_zero,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [N.a_periods]
  split_ifs with h1 h2 h2 <;> simp_all

theorem fayLat_B (n : ℕ) (i : ι ⊕ Unit) :
    (fun j => fayΩ hcharts he₁ he₂ N D n i j) ∈ fayLat hcharts he₁ he₂ N D n := by
  refine ⟨(0, fun k => if k = i then 1 else 0), funext fun j => ?_⟩
  simp only [fayLatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, Int.cast_zero,
    zero_add, Int.cast_ite, Int.cast_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **An Abel–Jacobi map of the `n`-th fibre modulo the period lattice**: in every chart a
primitive modulo `Λ_n` of Codex's forms. -/
def AbelJacobiMod (n : ℕ) : Prop :=
  ∃ Φ : Fiber B (N.parameter n) → (ι ⊕ Unit → ℂ) ⧸ fayLat hcharts he₁ he₂ N D n,
    ∀ i, QPrim (fayLat hcharts he₁ he₂ N D n)
      (fun j => coefficient (fayForm hcharts he₁ he₂ N n j) i)
      (fun z => Φ (((fibAt hcharts he₁ he₂ N n).chart i).symm z))
      ((fibAt hcharts he₁ he₂ N n).chart i).target

/-- **(γ′) from an Abel–Jacobi map modulo the lattice.** -/
theorem latticePeriods_of_abelJacobiMod (n : ℕ) (h : AbelJacobiMod hcharts he₁ he₂ N D n) :
    LatticePeriods hcharts he₁ he₂ N D n := by
  obtain ⟨Φ, hΦ⟩ := h
  intro γ
  obtain ⟨⟨p, q⟩, hpq⟩ := chain_mem_of_qprim (fayForm hcharts he₁ he₂ N n) Φ hΦ γ.chain
    γ.closed
  exact ⟨p, q, fun j => (congrFun hpq j).symm⟩

end Fibre

variable {g d : ℕ}

/-- (γ″) on the `m`-th fibre of a level. -/
abbrev LevelAbelJacobiMod (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) : Prop :=
  AbelJacobiMod L.hcharts L.he₁ L.he₂ T.base.N T.base.P m

theorem levelLatticePeriods_of (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    (h : LevelAbelJacobiMod L T m) : LevelLatticePeriods L T m :=
  latticePeriods_of_abelJacobiMod _ _ _ _ _ m h

end ArithCoh.Jorgenson.Degeneration.MarkingLift
