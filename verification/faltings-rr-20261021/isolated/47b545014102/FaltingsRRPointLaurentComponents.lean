import FaltingsRRPointEquationCofactors
import RequestProject.SerreLambda.ExtEquationChangeOrientation
import RequestProject.PNSerreDuality.LaurentTracePairing
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Order.Interval.Finset.Fin
import Lean.Util.CollectAxioms

/-! SOURCE ONLY. The actual affine-point equations X_(r+1)-a_r X_0.
These are the proposed components of the SAME point Koszul/Čech class,
not a new trace or a finite-duality hypothesis. The finite closedness
identity and the existing roof/augmentation attachment are not claimed. -/
set_option stderrAsMessages false
noncomputable section
open scoped BigOperators Classical
open ArithCoh.SerreLambda ArithCoh.SerreLambda.ExtEquationChange
open ArithCoh.Laurent ArithCoh.PNSerre ArithCoh.CechSys
namespace ArithCoh.Faltings.RRPointLaurent
variable {R : Type} [CommRing R] {N : ℕ}

/-- The original coefficient column m_i of X_(r+1)-a_r X_0. -/
def pointColumn (a : Fin N → R) : Fin (N+1) → Module.Dual R (Fin N → R) :=
  Fin.cases (-∑ r, a r • (LinearMap.proj r)) (fun r => LinearMap.proj r)

/-- Denominator exponent of the literal standard-open intersection U_I. -/
def inverseOpenExponent (I : Finset (Fin (N+1))) : Fin (N+1) → ℤ :=
  fun i => if i ∈ I then -1 else 0

/-- The exterior functional is evaluated on the ORIGINAL recursive equation
term through its existing adapter. In particular the factor choose(j,2)
is NOT manually inserted twice. -/
def pointExteriorCoefficient (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hI : (Finset.univ \ I).card = j) :
    EquationHomTerm R N j :=
  ((-1 : R) ^ ((∑ i ∈ Finset.univ \ I, i.val) + j)) •
    (exteriorPower.pairingDual R (Fin N → R) j
      (exteriorPower.ιMulti R j (fun k =>
        pointColumn a ((Finset.univ \ I).orderEmbOfFin hI k)))).comp
      (equationExteriorEquiv R N j).toLinearMap

/-- A literal Laurent-valued Hom cochain, before the chosen free-basis slot
conversion of s3bPolyData. The displayed monomial already has the required
homogeneous degree j-N-1. -/
def pointLaurentComponent (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) : EquationTerm R N j →ₗ[R] L (Fin (N+1)) R :=
  if hI : (Finset.univ \ I).card = j then
    (Finsupp.lsingle (inverseOpenExponent I)).comp
      (pointExteriorCoefficient a j I hI)
  else 0

/-- The actual scalar coordinate, with no chosen rescaling. -/
theorem pointLaurentComponent_apply (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hI : (Finset.univ \ I).card = j)
    (x : EquationTerm R N j) :
    pointLaurentComponent a j I x =
      Finsupp.single (inverseOpenExponent I)
        (pointExteriorCoefficient a j I hI x) := by
  simp only [pointLaurentComponent, dif_pos hI, LinearMap.comp_apply,
    Finsupp.lsingle_apply]

/-- Each fixed denominator has the exact homogeneous degree of the actual
Koszul dual twist O(j-N-1), and poles only along its stated intersection. -/
theorem pointLaurentComponent_adm (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hI : (Finset.univ \ I).card = j)
    (x : EquationTerm R N j) :
    Adm ((j : ℤ) - N - 1) I (pointLaurentComponent a j I x) := by
  rw [pointLaurentComponent_apply a j I hI]
  intro e he
  obtain ⟨rfl, _⟩ := (Finsupp.mem_support_single _ _ _).mp he
  constructor
  · have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simp only [Finset.card_univ, Fintype.card_fin, hI] at hc
    have hs : (∑ i : Fin (N+1), inverseOpenExponent I i) = -(I.card : ℤ) := by
      simp [inverseOpenExponent]
    rw [hs]
    omega
  · intro i hi
    by_contra hn
    simp [ArithCoh.Laurent.neg, inverseOpenExponent, hn] at hi

/-- The same entry is concentrated in the actual Cech degree N-j. -/
theorem pointLaurentComponent_conc (a : Fin N → R) (j : ℕ) (hj : j ≤ N)
    (x : EquationTerm R N j) :
    (constSys (Fin (N+1)) R).Conc (N-j+1) (fun I => pointLaurentComponent a j I x) := by
  intro I hI
  have h : (Finset.univ \ I).card ≠ j := by
    intro hc
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simp only [Finset.card_univ, Fintype.card_fin, hc] at hcard
    omega
  simp only [pointLaurentComponent, dif_neg h, LinearMap.zero_apply]

/-- This identity is exactly the recursive-generator orientation already
proved by the accepted equation-change adapter. -/
theorem pointTopExteriorCoefficient (a : Fin N → R)
    (I : Finset (Fin (N+1))) (hI : (Finset.univ \ I).card = N) :
    pointExteriorCoefficient a N I hI (equationTopGenerator R N) =
      (-1 : R) ^ ((∑ i ∈ Finset.univ \ I, i.val) + N + N.choose 2) *
        (Matrix.of fun r k =>
          pointColumn a ((Finset.univ \ I).orderEmbOfFin hI k)
            (Pi.basisFun R (Fin N) r)).det := by
  simp only [pointExteriorCoefficient, LinearMap.smul_apply,
    LinearMap.comp_apply]
  have ht : equationExteriorEquiv R N N (equationTopGenerator R N) =
      (-1 : R)^(N.choose 2) • exteriorPower.ιMulti R N (Pi.basisFun R (Fin N)) := by
    apply Subtype.ext
    exact equationExteriorEquiv_top_choose R N
  change (-1 : R)^((∑ i ∈ Finset.univ \ I, i.val) + N) •
    (exteriorPower.pairingDual R (Fin N → R) N
      (exteriorPower.ιMulti R N (fun k =>
        pointColumn a ((Finset.univ \ I).orderEmbOfFin hI k))))
      ((equationExteriorEquiv R N N) (equationTopGenerator R N)) = _
  rw [ht]
  rw [map_smul, exteriorPower.pairingDual_ιMulti_ιMulti,
    smul_smul, ← pow_add, smul_eq_mul]



/-- The coefficient-column formula is the literal point-equation matrix. -/
private theorem pointColumn_basis (a : Fin N → R) (i : Fin (N+1)) (r : Fin N) :
    pointColumn a i (Pi.basisFun R (Fin N) r) = pointEquationMatrix a r i := by
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [pointColumn, pointEquationMatrix, Pi.basisFun_apply,
      Pi.single_apply, eq_comm]

/-- At the top Koszul column on U_i the fixed cochain is a_i/X_i. -/
theorem pointLaurentComponent_top_singleton (a : Fin N → R) (i : Fin (N+1)) :
    pointLaurentComponent a N {i} (equationTopGenerator R N) =
      Finsupp.single (inverseOpenExponent {i}) (pointHomogeneousCoordinate a i) := by
  have hc : (Finset.univ \ {i}).card = N := by
    rw [Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [pointLaurentComponent_apply a N {i} hc, pointTopExteriorCoefficient]
  have he : (Finset.univ \ {i}).orderEmbOfFin hc = Fin.succAboveOrderEmb i := by
    simpa only [Finset.compl_eq_univ_sdiff] using
      Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb i
  simp only [he, Fin.succAboveOrderEmb_apply, pointColumn_basis]
  rw [Finset.sdiff_singleton_eq_erase]
  exact congrArg (Finsupp.single (inverseOpenExponent {i}))
    (pointEquationMatrix_topCoefficient a i)

/-- The degree-zero Koszul component is exactly the normalized Laurent
monomial. There is no factorial, determinant, or adjustable unit here. -/
theorem pointLaurentComponent_zero_univ (a : Fin N → R) :
    pointLaurentComponent a 0 Finset.univ ((equationZeroEquiv R N).symm 1) =
      Finsupp.single (topExp N) 1 := by
  have hc : (Finset.univ \ (Finset.univ : Finset (Fin (N+1)))).card = 0 := by simp
  rw [pointLaurentComponent_apply a 0 Finset.univ hc]
  have he : inverseOpenExponent (Finset.univ : Finset (Fin (N+1))) = topExp N := by
    funext i
    simp [inverseOpenExponent, topExp]
  rw [he]
  apply congrArg (Finsupp.single (topExp N))
  have ht : equationExteriorEquiv R N 0 ((equationZeroEquiv R N).symm 1) =
      exteriorPower.ιMulti R 0 (fun i : Fin 0 => Fin.elim0 i) := by
    apply Subtype.ext
    rw [equationExteriorEquiv_zero_coe, LinearEquiv.apply_symm_apply]
    simp
  simp only [pointExteriorCoefficient, LinearMap.smul_apply,
    LinearMap.comp_apply, Finset.sdiff_self, Finset.sum_empty,
    zero_add, pow_zero, one_smul]
  change (exteriorPower.pairingDual R (Fin N → R) 0
    (exteriorPower.ιMulti R 0 (fun k => pointColumn a (Fin.elim0 k))))
      ((equationExteriorEquiv R N 0) ((equationZeroEquiv R N).symm 1)) = 1
  rw [ht, exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_isEmpty]

end ArithCoh.Faltings.RRPointLaurent

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RRPointLaurent.pointLaurentComponent_adm,
      ``ArithCoh.Faltings.RRPointLaurent.pointLaurentComponent_top_singleton,
      ``ArithCoh.Faltings.RRPointLaurent.pointLaurentComponent_zero_univ] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
