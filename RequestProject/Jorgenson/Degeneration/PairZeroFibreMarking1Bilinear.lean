module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AnalyticReduction
public import RequestProject.Theta.Surface.CupUnimodular

/-!
# Member 1 of the (2,1) pair: the Fay conditions from the theta package's bilinear machinery

The theta package (`Theta/Surface/LoopAreaAnalytic`, `LoopIntersection`, `ChordRealize`,
`CupUnimodular`) gives, on any compact connected surface with a finite holomorphic atlas **and the
Hodge input** `HodgeDecompositionExistsSmooth`, for every ℤ-basis `b` of the loop-period group `Λ`:

* a real alternating area matrix (`isRealAreaMatrix_cupMatrix`), unique since `K Eᵀ = 1`
  (`areaMatrix_mul_intersection`, `E = intersectionMatrix b`, which is choice-free);
* integrality of `E` (`loopIntersectionIntegral_of_hodge`).

It does **not** compute `E` for prescribed loops. On the `m`-th genus-2 fibre `pz1Fib m` we
apply it to Codex's four period functionals `pz1Per m = (A₁, A₂, B₁, B₂)`:

* `pz1_genus`: `genus (pz1Fib m) = 2` (unconditional; the Fay forms are a basis).
* `pz1_symm_area_of_isRealAreaMatrix` (unconditional algebra): if the standard symplectic matrix
  `pz1Std` is a real area matrix of `pz1Per m`, then (α′) `PZ1PeriodSymm` and (β′) `PZ1AreaBasis`.
* `pz1_isRealAreaMatrix_of_intersection`: under Hodge, for a ℤ-basis `b` of `Λ` with `b = pz1Per m`
  and `intersectionMatrix b = pz1Std`, `pz1Std` is a real area matrix.
* `pz1_intersection_eq_of_near`: under Hodge, integrality turns `|E − pz1Std| < 1/2` (entrywise)
  into `E = pz1Std`.
* `pz1_lattice_of_basis`: a ℤ-basis `b = pz1Per m` of `Λ` gives (γ′) `PZ1LatticePeriods`.
* **`pz1_fay_of_hodge_basis`** and **`pairZeroSyncFayCore_I₁Prop_of_hodge_basis`**: `I₁` from,
  eventually in `m`: Hodge on `pz1Fib m`, Codex's four functionals forming a ℤ-basis of `Λ`, and
  their intersection matrix lying within `1/2` of the standard one.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex Matrix
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking

attribute [local instance] pzCS pzMan

/-! ### The four period functionals and the standard matrix -/

/-- Codex's B-period functionals. -/
abbrev pz1B (m : ℕ) (j : Unit ⊕ Unit) : ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] ℂ :=
  ArithCoh.Theta.chartChainIntegral _ (pz1Bcyc m j)

/-- Codex's four period functionals, in the order `(A₁, A₂, B₁, B₂)`. -/
def pz1Per (m : ℕ) : Fin 4 → (ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] ℂ) :=
  ![pz1A m pzU₁, pz1A m pzU₂, pz1B m pzU₁, pz1B m pzU₂]

/-- The standard symplectic matrix in the order `(A₁, A₂, B₁, B₂)`. -/
def pz1Std : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

theorem pz1B_W (m : ℕ) (i j : Unit ⊕ Unit) : pz1B m i (pz1W m j) = pz1Ω m i j := by
  rw [ArithCoh.Theta.chartChainIntegral_differentialToHolForm]
  rfl

theorem pz1Std_transpose_mul : pz1Stdᵀ * pz1Std = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pz1Std, Matrix.mul_apply, Fin.sum_univ_four]

/-! ### The genus -/

/-- The A-period coordinates `holForms ≃ ℂ²`. -/
def pz1Coord (m : ℕ) : ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] (Unit ⊕ Unit → ℂ) :=
  LinearMap.pi fun j => pz1A m j

theorem pz1Coord_bijective (m : ℕ) : Function.Bijective (pz1Coord m) := by
  constructor
  · intro f g h
    have h1 : pz1A m pzU₁ f = pz1A m pzU₁ g := congrFun h pzU₁
    have h2 : pz1A m pzU₂ f = pz1A m pzU₂ g := congrFun h pzU₂
    rw [pz1_span m f, pz1_span m g, h1, h2]
  · intro c
    refine ⟨c pzU₁ • pz1W m pzU₁ + c pzU₂ • pz1W m pzU₂, funext fun j => ?_⟩
    change pz1A m j _ = c j
    rw [map_add, map_smul, map_smul, pz1A_W, pz1A_W]
    rcases j with ⟨⟩ | ⟨⟩ <;> simp

/-- **The fibre `pz1Fib m` has genus 2.** -/
theorem pz1_genus (m : ℕ) : ArithCoh.Theta.genus (pz1Fib m) = 2 := by
  unfold ArithCoh.Theta.genus
  rw [(LinearEquiv.ofBijective (pz1Coord m) (pz1Coord_bijective m)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  rfl

/-! ### (α′) and (β′) from the standard real area matrix (algebra) -/

/-- **Algebra**: if the standard symplectic matrix is a real area matrix of Codex's four period
functionals, Codex's period matrix is symmetric and satisfies the area identity. -/
theorem pz1_symm_area_of_isRealAreaMatrix (m : ℕ)
    (h : ArithCoh.Theta.IsRealAreaMatrix (pz1Per m) pz1Std) :
    PZ1PeriodSymm m ∧ PZ1AreaBasis m := by
  obtain ⟨hβ, hα⟩ := h
  have hval : ∀ (x y : Fin 4 → ℂ), x ⬝ᵥ (pz1Std.map ((↑) : ℝ → ℂ) *ᵥ y) =
      x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1 := by
    intro x y
    simp [pz1Std, dotProduct, mulVec, Fin.sum_univ_four]
    ring
  refine ⟨?_, fun Pt j k => ?_⟩
  · have h1 := hα (pz1W m pzU₁) (pz1W m pzU₂)
    rw [hval] at h1
    simp only [pz1Per, Matrix.cons_val, pz1A_W, pz1B_W] at h1
    simp at h1
    unfold PZ1PeriodSymm
    linear_combination h1
  · rw [hβ Pt, hval]
    simp only [pz1Per, Matrix.cons_val, pz1A_W, pz1B_W]
    rcases j with ⟨⟩ | ⟨⟩ <;> rcases k with ⟨⟩ | ⟨⟩ <;> simp

/-! ### The Hodge-conditional inputs -/

section Hodge

variable (m : ℕ)

/-- **Under Hodge, a ℤ-basis of `Λ` formed by Codex's functionals with standard intersection
matrix has the standard real area matrix.** -/
theorem pz1_isRealAreaMatrix_of_intersection
    (hH : ArithCoh.Theta.HodgeDecompositionExistsSmooth (pz1Fib m))
    (b : Module.Basis (Fin 4) ℤ (ArithCoh.Theta.loopPeriods (pz1Fib m)))
    (hb : ∀ r, (b r : ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] ℂ) = pz1Per m r)
    (hE : ArithCoh.Theta.intersectionMatrix b = pz1Std) :
    ArithCoh.Theta.IsRealAreaMatrix (pz1Per m) pz1Std := by
  obtain ⟨P⟩ := ArithCoh.Theta.exists_smoothChartPartition (S := pz1Fib m)
  obtain ⟨-, hK⟩ := ArithCoh.Theta.isRealAreaMatrix_cupMatrix hH b P
  have hKE := ArithCoh.Theta.areaMatrix_mul_intersection b (by rw [pz1_genus]) hK
  rw [hE] at hKE
  have hK' : ArithCoh.Theta.cupMatrix b P.toChartPartition = pz1Std := by
    calc ArithCoh.Theta.cupMatrix b P.toChartPartition
        = ArithCoh.Theta.cupMatrix b P.toChartPartition * (pz1Stdᵀ * pz1Std) := by
          rw [pz1Std_transpose_mul, Matrix.mul_one]
      _ = pz1Std := by rw [← Matrix.mul_assoc, hKE, Matrix.one_mul]
  rw [hK'] at hK
  have hfun : (fun r => (b r : ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] ℂ)) = pz1Per m :=
    funext hb
  rwa [hfun] at hK

/-- **Integrality (under Hodge)**: an intersection matrix within `1/2` of the standard one is the
standard one. -/
theorem pz1_intersection_eq_of_near
    (hH : ArithCoh.Theta.HodgeDecompositionExistsSmooth (pz1Fib m))
    (b : Module.Basis (Fin 4) ℤ (ArithCoh.Theta.loopPeriods (pz1Fib m)))
    (hnear : ∀ t s, |ArithCoh.Theta.intersectionMatrix b t s - pz1Std t s| < 1 / 2) :
    ArithCoh.Theta.intersectionMatrix b = pz1Std := by
  have hg : 4 = 2 * ArithCoh.Theta.genus (pz1Fib m) := by rw [pz1_genus]
  let e : Fin 4 ≃ Fin (2 * ArithCoh.Theta.genus (pz1Fib m)) := finCongr hg
  obtain ⟨E, hEint⟩ := ArithCoh.Theta.loopIntersectionIntegral_of_hodge hH (b.reindex e)
  have hentry : ∀ t s, ArithCoh.Theta.intersectionMatrix b t s = (E (e t) (e s) : ℝ) := by
    intro t s
    have h := congrFun (congrFun hEint (e t)) (e s)
    simp only [Matrix.map_apply] at h
    rw [h]
    simp [ArithCoh.Theta.intersectionMatrix, Module.Basis.reindex_apply]
  have hStd : ∀ t s, ∃ k : ℤ, pz1Std t s = k := by
    intro t s
    fin_cases t <;> fin_cases s <;>
      first
        | (refine ⟨0, ?_⟩; norm_num [pz1Std]; done)
        | (refine ⟨1, ?_⟩; norm_num [pz1Std]; done)
        | (refine ⟨-1, ?_⟩; norm_num [pz1Std])
  ext t s
  obtain ⟨k, hk⟩ := hStd t s
  have h := hnear t s
  rw [hentry, hk, ← Int.cast_sub] at h
  have := ArithCoh.Theta.int_eq_zero_of_abs_lt h
  rw [hentry, hk, sub_eq_zero.mp this]

/-- **(γ′) from a basis**: if Codex's four functionals form a ℤ-basis of `Λ`, the Fay periods of
every closed chart chain are lattice vectors. -/
theorem pz1_lattice_of_basis
    (b : Module.Basis (Fin 4) ℤ (ArithCoh.Theta.loopPeriods (pz1Fib m)))
    (hb : ∀ r, (b r : ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] ℂ) = pz1Per m r) :
    PZ1LatticePeriods m := by
  intro γ
  set c := b.repr ⟨ArithCoh.Theta.chainIntegral _ γ, ArithCoh.Theta.chainIntegral_mem_loopPeriods γ⟩
  refine ⟨Sum.elim (fun _ => c 0) (fun _ => c 1), Sum.elim (fun _ => c 2) (fun _ => c 3),
    fun j => ?_⟩
  have h := ArithCoh.Theta.loopPeriod_expand b
    ⟨ArithCoh.Theta.chainIntegral _ γ, ArithCoh.Theta.chainIntegral_mem_loopPeriods γ⟩ (pz1W m j)
  change ArithCoh.Theta.chainIntegral _ γ (pz1W m j) = _ at h
  rw [pz1_chainIntegral_W] at h
  rw [h, Fin.sum_univ_four]
  simp only [hb, pz1Per, Matrix.cons_val, pz1A_W, pz1B_W]
  rcases j with ⟨⟩ | ⟨⟩ <;> simp [c] <;> ring

/-- **The three Fay conditions on the `m`-th fibre from Hodge, a ℤ-basis, and a near-standard
intersection matrix.** -/
theorem pz1_fay_of_hodge_basis
    (hH : ArithCoh.Theta.HodgeDecompositionExistsSmooth (pz1Fib m))
    (b : Module.Basis (Fin 4) ℤ (ArithCoh.Theta.loopPeriods (pz1Fib m)))
    (hb : ∀ r, (b r : ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] ℂ) = pz1Per m r)
    (hnear : ∀ t s, |ArithCoh.Theta.intersectionMatrix b t s - pz1Std t s| < 1 / 2) :
    PZ1PeriodSymm m ∧ PZ1AreaBasis m ∧ PZ1LatticePeriods m := by
  obtain ⟨hα, hβ⟩ := pz1_symm_area_of_isRealAreaMatrix m
    (pz1_isRealAreaMatrix_of_intersection m hH b hb (pz1_intersection_eq_of_near m hH b hnear))
  exact ⟨hα, hβ, pz1_lattice_of_basis m b hb⟩

end Hodge

/-- The Hodge-conditional hypothesis on the `m`-th fibre: Hodge, Codex's four functionals form a
ℤ-basis of `Λ`, and their intersection matrix is within `1/2` of the standard one. -/
def PZ1HodgeBasis (m : ℕ) : Prop :=
  ArithCoh.Theta.HodgeDecompositionExistsSmooth (pz1Fib m) ∧
    ∃ b : Module.Basis (Fin 4) ℤ (ArithCoh.Theta.loopPeriods (pz1Fib m)),
      (∀ r, (b r : ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] ℂ) = pz1Per m r) ∧
      ∀ t s, |ArithCoh.Theta.intersectionMatrix b t s - pz1Std t s| < 1 / 2

/-- **`I₁` from the Hodge-conditional hypothesis, eventually in `m`.** -/
theorem pairZeroSyncFayCore_I₁Prop_of_hodge_basis (h : ∀ᶠ m in atTop, PZ1HodgeBasis m) :
    pairZeroSyncFayCore.I₁Prop := by
  have h' := h.mono fun m hm => by
    obtain ⟨hH, b, hb, hnear⟩ := hm
    exact pz1_fay_of_hodge_basis m hH b hb hnear
  exact pairZeroSyncFayCore_I₁Prop_of_fay (h'.mono fun _ hm => hm.1)
    (h'.mono fun _ hm => hm.2.1) (h'.mono fun _ hm => hm.2.2)

end ArithCoh.Jorgenson.Degeneration.PairZero
