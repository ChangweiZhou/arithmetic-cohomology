import RequestProject.Faltings.Calculus.FibreFamilyDecomposition
import RequestProject.Faltings.Calculus.HodgeIndex_Interfaces
import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 4(d): the actual fibre pairing

Transports the actual weighted fibre-component data to `Fin`-indexed
`FibrePairing`s via `Fintype.equivFin`, using the diagonally rescaled
matrix `scaledFibreMatrix`. The `FibrePairing` axioms (`symm`, `rowSum`,
`offDiag_nonneg`) are proved from the actual geometry; connectivity is
transported from the dual graph (`MatrixReachable`) to `FibreConnected`
via `matrixReachable_to_fibreConnected`. Assembles the `FibreFamily`
for the signature theorem.

Remaining named geometric inputs: those of `WeightedZariskiFibreData`
(`fibre_orth`, `off_nonneg`, `connected`) and of `ZariskiFibreFamily`
(`cross_orth`, `fibre_ne_zero`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings.Arithmetic
open FaltingsCalculus

variable {X : Formal.ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {S : Formal.ArakelovSetup X Div}
variable (W : WeightedZariskiFibreData S)

/-- The actual intersection matrix transported to `Fin n`. -/
def WeightedZariskiFibreData.finMat :
    Fin (Fintype.card W.ι) → Fin (Fintype.card W.ι) → ℝ :=
  fun i j => W.mat ((Fintype.equivFin W.ι).symm i) ((Fintype.equivFin W.ι).symm j)

/-- The multiplicities transported to `Fin n`. -/
def WeightedZariskiFibreData.finMult : Fin (Fintype.card W.ι) → ℝ :=
  fun i => W.mult ((Fintype.equivFin W.ι).symm i)

theorem WeightedZariskiFibreData.finMat_symm
    (i j : Fin (Fintype.card W.ι)) :
    W.finMat i j = W.finMat j i :=
  W.mat_symm _ _

theorem WeightedZariskiFibreData.finMult_pos
    (i : Fin (Fintype.card W.ι)) :
    0 < W.finMult i :=
  W.mult_pos _

theorem WeightedZariskiFibreData.finMat_fibre
    (i : Fin (Fintype.card W.ι)) :
    ∑ j, W.finMat i j * W.finMult j = 0 := by
  have hreidx : (∑ j : Fin (Fintype.card W.ι), W.finMat i j * W.finMult j)
      = ∑ j' : W.ι,
        W.mat ((Fintype.equivFin W.ι).symm i) j' * W.mult j' := by
    have h := (Equiv.sum_comp (Fintype.equivFin W.ι).symm
      (fun j' : W.ι =>
        W.mat ((Fintype.equivFin W.ι).symm i) j' * W.mult j')).symm
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [hreidx]
  exact W.fibre_orth _

theorem WeightedZariskiFibreData.finMat_off_nonneg
    (i j : Fin (Fintype.card W.ι)) (hij : i ≠ j) :
    0 ≤ W.finMat i j := by
  unfold WeightedZariskiFibreData.finMat
  apply W.off_nonneg
  intro heq
  exact hij ((Fintype.equivFin W.ι).symm.injective heq)

/-- `MatrixReachable` transports along the index equivalence. -/
theorem WeightedZariskiFibreData.finMat_reachable
    {i j : W.ι} (h : MatrixReachable W.mat i j) :
    MatrixReachable W.finMat
      ((Fintype.equivFin W.ι) i) ((Fintype.equivFin W.ι) j) := by
  induction h with
  | refl v => exact MatrixReachable.refl _
  | @edge v w hlt =>
      have hpos : 0 < W.finMat ((Fintype.equivFin W.ι) v)
          ((Fintype.equivFin W.ι) w) := by
        unfold WeightedZariskiFibreData.finMat
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hlt
      exact MatrixReachable.edge hpos
  | symm _ ih => exact MatrixReachable.symm ih
  | trans _ _ ih1 ih2 => exact MatrixReachable.trans ih1 ih2

theorem WeightedZariskiFibreData.finMat_connected
    (i j : Fin (Fintype.card W.ι)) :
    MatrixReachable W.finMat i j := by
  rw [← (Fintype.equivFin W.ι).apply_symm_apply i,
      ← (Fintype.equivFin W.ι).apply_symm_apply j]
  exact W.finMat_reachable (W.connected _ _)

theorem WeightedZariskiFibreData.scaled_connected
    (i j : Fin (Fintype.card W.ι)) :
    MatrixReachable (scaledFibreMatrix W.finMat W.finMult) i j :=
  scaledFibreMatrix_reachable W.finMat W.finMult W.finMult_pos
    (W.finMat_connected i j)

/-- `MatrixReachable` implies `FibreConnected` for fibre matrices.
The edge case uses diagonal nonpositivity (from zero row sums and
nonnegative off-diagonal) to extract `v ≠ w` from `0 < M v w`. -/
theorem matrixReachable_to_fibreConnected {n : ℕ}
    (M : Fin n → Fin n → ℝ)
    (hSym : ∀ i j, M i j = M j i)
    (hRow : ∀ i, ∑ k, M i k = 0)
    (hOff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hConn : ∀ i j, MatrixReachable M i j) :
    FibreConnected M := by
  have hdiag : ∀ v, M v v ≤ 0 := by
    intro v
    have hsum : ∑ k, M v k
        = M v v + ∑ k ∈ Finset.univ.erase v, M v k := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase v, M v k := by
      apply Finset.sum_nonneg
      intro k hk
      exact hOff v k (Ne.symm (Finset.ne_of_mem_erase hk))
    have h0 := hRow v
    rw [hsum] at h0
    linarith
  have hadj_symm : Symmetric (FibreAdjacent M) := by
    intro x y hxy
    obtain ⟨hne, hne0⟩ := hxy
    refine ⟨Ne.symm hne, ?_⟩
    have hswap : M y x = M x y := hSym y x
    rw [hswap]
    exact hne0
  have rt_symm : ∀ {a b : Fin n},
      Relation.ReflTransGen (FibreAdjacent M) a b →
      Relation.ReflTransGen (FibreAdjacent M) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h2 ih => exact Relation.ReflTransGen.head (hadj_symm h2) ih
  have key : ∀ {a b : Fin n}, MatrixReachable M a b →
      Relation.ReflTransGen (FibreAdjacent M) a b := by
    intro a b h
    induction h with
    | refl v => exact Relation.ReflTransGen.refl
    | @edge v w hlt =>
        have hne : v ≠ w := by
          intro heq
          subst heq
          have hd := hdiag v
          linarith
        exact Relation.ReflTransGen.single ⟨hne, ne_of_gt hlt⟩
    | symm _ ih => exact rt_symm ih
    | trans _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2
  intro j k
  exact key (hConn j k)

/-- The actual `FibrePairing`: the diagonally rescaled actual matrix. -/
def WeightedZariskiFibreData.toFibrePairing :
    FibrePairing (Fintype.card W.ι) where
  M := scaledFibreMatrix W.finMat W.finMult
  symm := scaledFibreMatrix_symmetric W.finMat W.finMult W.finMat_symm
  rowSum := scaledFibreMatrix_row_zero W.finMat W.finMult W.finMat_fibre
  offDiag_nonneg := fun i j hij =>
    scaledFibreMatrix_off_nonneg W.finMat W.finMult W.finMult_pos
      W.finMat_off_nonneg i j hij

/-- The actual fibre pairing is connected. -/
theorem WeightedZariskiFibreData.toFibrePairing_connected :
    FibreConnected W.toFibrePairing.M :=
  matrixReachable_to_fibreConnected (scaledFibreMatrix W.finMat W.finMult)
    (scaledFibreMatrix_symmetric W.finMat W.finMult W.finMat_symm)
    (scaledFibreMatrix_row_zero W.finMat W.finMult W.finMat_fibre)
    (fun i j hij => scaledFibreMatrix_off_nonneg W.finMat W.finMult
      W.finMult_pos W.finMat_off_nonneg i j hij)
    (fun i j => W.scaled_connected i j)

/-- The `FibreFamily` assembled from actual fibre-component geometry. -/
def ZariskiFibreFamily.toFibreFamily (F : ZariskiFibreFamily S) :
    FibreFamily where
  Place := F.Place
  fintypePlace := F.fintypePlace
  rank := fun v => Fintype.card (F.fibre v).ι
  fibre := fun v => (F.fibre v).toFibrePairing
  conn := fun v => (F.fibre v).toFibrePairing_connected
  rankPos := fun v => by
    by_contra hle
    push_neg at hle
    have hcard : Fintype.card (F.fibre v).ι = 0 := Nat.le_zero.mp hle
    haveI : IsEmpty (F.fibre v).ι := Fintype.card_eq_zero_iff.mp hcard
    have hzero : (F.fibre v).fibreDiv = 0 := by
      show ∑ i : (F.fibre v).ι, (F.fibre v).mult i • (F.fibre v).comp i = 0
      rw [Finset.univ_eq_empty]
      simp
    exact F.fibre_ne_zero v hzero

end ArithCoh.Faltings.Calculus
