import FaltingsRRPointEquationCofactors
import FaltingsRRPointContraction
import RequestProject.SerreLambda.ExtEquationChangeOrientation
import RequestProject.PNSerreDuality.LaurentTracePairing
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Order.Interval.Finset.Fin

/-! SOURCE ONLY, UNCOMPILED indexed successor. It reuses the retained exact
Laplace/Cech sign proof bodies with the actual containing coordinate i₀.
The equations are X_(i₀.succAbove r)-a_r X_i₀, not chart-zero equations.
These are the proposed components of the SAME point Koszul/Čech class,
not a new trace or a finite-duality hypothesis. The coefficient closedness has a body; TOTAL packaging and the original
Cartier quotient/dfG attachment are still not claimed. -/
noncomputable section
open scoped BigOperators Classical
open ArithCoh.SerreLambda ArithCoh.SerreLambda.ExtEquationChange
open ArithCoh.Laurent ArithCoh.PNSerre ArithCoh.CechSys
namespace ArithCoh.Faltings.RRIndexedPointLaurent
variable {R : Type} [CommRing R] {N : ℕ}
variable (i₀ : Fin (N+1))

/-- The original coefficient column m_i of X_(r+1)-a_r X_0. -/
def pointColumn (a : Fin N → R) (i : Fin (N+1)) : Module.Dual R (Fin N → R) :=
  ∑ r, ((if i = i₀.succAbove r then 1 else 0) - (if i = i₀ then a r else 0)) •
    LinearMap.proj r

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
        pointColumn i₀ a ((Finset.univ \ I).orderEmbOfFin hI k)))).comp
      (equationExteriorEquiv R N j).toLinearMap

/-- A literal Laurent-valued Hom cochain, before the chosen free-basis slot
conversion of s3bPolyData. The displayed monomial already has the required
homogeneous degree j-N-1. -/
def pointLaurentComponent (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) : EquationTerm R N j →ₗ[R] L (Fin (N+1)) R :=
  if hI : (Finset.univ \ I).card = j then
    (Finsupp.lsingle (inverseOpenExponent I)).comp
      (pointExteriorCoefficient i₀ a j I hI)
  else 0

/-- The actual scalar coordinate, with no chosen rescaling. -/
theorem pointLaurentComponent_apply (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hI : (Finset.univ \ I).card = j)
    (x : EquationTerm R N j) :
    pointLaurentComponent i₀ a j I x =
      Finsupp.single (inverseOpenExponent I)
        (pointExteriorCoefficient i₀ a j I hI x) := by
  simp only [pointLaurentComponent, dif_pos hI, LinearMap.comp_apply,
    Finsupp.lsingle_apply]

/-- Each fixed denominator has the exact homogeneous degree of the actual
Koszul dual twist O(j-N-1), and poles only along its stated intersection. -/
theorem pointLaurentComponent_adm (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hI : (Finset.univ \ I).card = j)
    (x : EquationTerm R N j) :
    Adm ((j : ℤ) - N - 1) I (pointLaurentComponent i₀ a j I x) := by
  rw [pointLaurentComponent_apply i₀ a j I hI]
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
    (constSys (Fin (N+1)) R).Conc (N-j+1) (fun I => pointLaurentComponent i₀ a j I x) := by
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
    pointExteriorCoefficient i₀ a N I hI (equationTopGenerator R N) =
      (-1 : R) ^ ((∑ i ∈ Finset.univ \ I, i.val) + N + N.choose 2) *
        (Matrix.of fun r k =>
          pointColumn i₀ a ((Finset.univ \ I).orderEmbOfFin hI k)
            (Pi.basisFun R (Fin N) r)).det := by
  simp only [pointExteriorCoefficient, LinearMap.smul_apply, LinearEquiv.coe_coe,
    LinearMap.comp_apply]
  have ht : equationExteriorEquiv R N N (equationTopGenerator R N) =
      (-1 : R)^(N.choose 2) • exteriorPower.ιMulti R N (Pi.basisFun R (Fin N)) := by
    apply Subtype.ext
    exact equationExteriorEquiv_top_choose R N
  rw [ht]
  rw [map_smul, exteriorPower.pairingDual_ιMulti_ιMulti,
    smul_smul, ← pow_add, smul_eq_mul]



/-- The degree-zero Koszul component is exactly the normalized Laurent
monomial. There is no factorial, determinant, or adjustable unit here. -/
theorem pointLaurentComponent_zero_univ (a : Fin N → R) :
    pointLaurentComponent i₀ a 0 Finset.univ ((equationZeroEquiv R N).symm 1) =
      Finsupp.single (topExp N) 1 := by
  have hc : (Finset.univ \ (Finset.univ : Finset (Fin (N+1)))).card = 0 := by simp
  rw [pointLaurentComponent_apply i₀ a 0 Finset.univ hc]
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
  simp only [pointExteriorCoefficient, LinearMap.smul_apply, LinearEquiv.coe_coe,
    LinearMap.comp_apply, Finset.sdiff_self, Finset.sum_empty,
    zero_add, pow_zero, one_smul, ht,
    exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_isEmpty]

/-- The exact two insertion positions in the standard point cover. -/
private theorem pointPartitionBelow (I : Finset (Fin (N+1))) (i : Fin (N+1)) :
    (I.filter (· < i)).card + ((Finset.univ \ I).filter (· < i)).card = i.val := by
  have hd : Disjoint (I.filter (· < i)) ((Finset.univ \ I).filter (· < i)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).2
      (Finset.mem_filter.mp hx).1
  have hu : I.filter (· < i) ∪ (Finset.univ \ I).filter (· < i) = Finset.Iio i := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_Iio]
    tauto
  have h := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd, Fin.card_Iio] at h
  exact h

/-- The original Cech insertion sign is the NEGATIVE of the corresponding
left-wedge insertion sign in the fixed degree-N totG differential. -/
private theorem pointCechInsertionSign (I : Finset (Fin (N+1)))
    (i : Fin (N+1)) (k : ℕ) :
    (sgn i (I.erase i) : R) *
        (-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + i.val + (k+1)) =
      -((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + k) *
        (-1 : R)^(((Finset.univ \ I).filter (· < i)).card)) := by
  have he : (I.erase i).filter (· < i) = I.filter (· < i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,
      fun h => ⟨⟨ne_of_lt h.2,h.1⟩,h.2⟩⟩
  have hp := pointPartitionBelow I i
  simp only [sgn, he, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← pow_add]
  have hh : (I.filter (· < i)).card +
      ((∑ r ∈ Finset.univ \ I, r.val) + i.val + (k+1)) =
      ((∑ r ∈ Finset.univ \ I, r.val) + k +
        ((Finset.univ \ I).filter (· < i)).card) +
          2 * (I.filter (· < i)).card + 1 := by omega
  rw [hh, pow_succ, pow_add, pow_add, pow_mul]
  simp


/-- The ordered complement used in the point cochain differs from prepending
its new column by precisely the original insertion-position sign. -/
private theorem pointSortedColumnInsertion (a : Fin N → R) (j : ℕ)
    (J : Finset (Fin (N+1))) (hJ : J.card = j)
    (i : Fin (N+1)) (hi : i ∉ J) :
    exteriorPower.ιMulti R (j+1) (fun r => pointColumn i₀ a
      ((insert i J).orderEmbOfFin (by simp [hi,hJ]) r)) =
      (-1 : ℤ)^((J.filter (· < i)).card) •
        exteriorPower.ιMulti R (j+1)
          (Fin.cons (pointColumn i₀ a i)
            (fun r => pointColumn i₀ a (J.orderEmbOfFin hJ r))) := by
  let K := insert i J
  have hK : K.card = j+1 := by simp [K,hi,hJ]
  let e := K.orderEmbOfFin hK
  let p : Fin (j+1) := (K.orderIsoOfFin hK).symm ⟨i,by simp [K]⟩
  have hp : e p = i := congrArg Subtype.val
    ((K.orderIsoOfFin hK).apply_symm_apply ⟨i,by simp [K]⟩)
  have hrem : (fun r => e (p.succAbove r)) = J.orderEmbOfFin hJ := by
    apply Finset.orderEmbOfFin_unique hJ
    · intro r
      have hm := K.orderEmbOfFin_mem hK (p.succAbove r)
      rcases Finset.mem_insert.mp hm with h | h
      · exact False.elim (Fin.succAbove_ne p r (e.injective (h.trans hp.symm)))
      · exact h
    · exact e.strictMono.comp (Fin.strictMono_succAbove p)
  have hbelow : (Finset.Iio p).image e = K.filter (· < i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨K.orderEmbOfFin_mem hK r,?_⟩
      rw [← hp]
      exact e.strictMono (Finset.mem_Iio.mp hr)
    · intro hx
      obtain ⟨hxK,hxi⟩ := Finset.mem_filter.mp hx
      have hx' : x ∈ Finset.univ.image e := by
        change x ∈ Finset.univ.image (K.orderEmbOfFin hK)
        rw [Finset.image_orderEmbOfFin_univ]
        exact hxK
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx'
      refine Finset.mem_image.mpr ⟨r,Finset.mem_Iio.mpr ?_,rfl⟩
      by_contra hn
      have hle := e.monotone (le_of_not_gt hn)
      rw [hp] at hle
      exact (not_lt_of_ge hle) hxi
  have hpos : p.val = (J.filter (· < i)).card := by
    have h := congrArg Finset.card hbelow
    rw [Finset.card_image_of_injective _ e.injective, Fin.card_Iio] at h
    simpa [K, Finset.filter_insert, lt_irrefl] using h
  have hv : p.insertNth (pointColumn i₀ a i)
      (fun r => pointColumn i₀ a (J.orderEmbOfFin hJ r)) =
        (fun r => pointColumn i₀ a (e r)) := by
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [hp]
    · funext r
      exact congrArg (pointColumn i₀ a) (congrFun hrem r).symm
  have hh := AlternatingMap.map_insertNth (exteriorPower.ιMulti R (j+1)) p
    (pointColumn i₀ a i) (fun r => pointColumn i₀ a (J.orderEmbOfFin hJ r))
  rw [hv,hpos] at hh
  exact hh

/-- The existing left-wedge operation, with the actual ordered point columns
fixed. This is a concrete coordinate map for this point cochain only. -/
private def pointLeftWedge (a : Fin N → R) (j : ℕ)
    (J : Finset (Fin (N+1))) (hJ : J.card = j) :
    Module.Dual R (Fin N → R) →ₗ[R]
      ⋀[R]^(j+1) (Module.Dual R (Fin N → R)) where
  toFun m := exteriorPower.ιMulti R (j+1)
    (Fin.cons m (fun r => pointColumn i₀ a (J.orderEmbOfFin hJ r)))
  map_add' m m' := AlternatingMap.map_vecCons_add _ _ m m'
  map_smul' r m := AlternatingMap.map_vecCons_smul _ _ r m

/-- A column already in the actual complement contributes zero, by the
alternating relation, not by cancellation of a chosen scalar. -/
private theorem pointLeftWedge_repeated (a : Fin N → R) (j : ℕ)
    (J : Finset (Fin (N+1))) (hJ : J.card = j)
    (i : Fin (N+1)) (hi : i ∈ J) :
    pointLeftWedge i₀ a j J hJ (pointColumn i₀ a i) = 0 := by
  have hi' : i ∈ Finset.univ.image (J.orderEmbOfFin hJ) := by
    rw [Finset.image_orderEmbOfFin_univ]
    exact hi
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi'
  exact (exteriorPower.ιMulti R (j+1)).map_eq_zero_of_eq _
    (i := 0) (j := r.succ) (by simp only [Fin.cons_zero, Fin.cons_succ, hr])
    (Fin.succ_ne_zero r).symm

/-- The weighted column sum is the ORIGINAL point equation vector. -/
theorem pointColumn_equations (a : Fin N → R) (X : Fin (N+1) → R) :
    (∑ i : Fin (N+1), X i • pointColumn i₀ a i) =
      ∑ r : Fin N, (X (i₀.succAbove r) - a r * X i₀) • LinearMap.proj r := by
  simp only [pointColumn, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_smul]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

/-- Each actual Cech face and its ordered left-wedge contribution have
opposite signs. The sign includes the original sgn, not a chosen convention. -/
private theorem pointColumn_face (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hJ : (Finset.univ \ I).card = j)
    (i : Fin (N+1)) (hi : i ∈ I) (x : R) :
    ((sgn i (I.erase i) : R) * x) •
      ((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + i.val + (j+1)) •
        exteriorPower.ιMulti R (j+1) (fun r => pointColumn i₀ a
          ((insert i (Finset.univ \ I)).orderEmbOfFin
            (by simp [Finset.mem_sdiff, hi, hJ]) r))) =
      -((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + j) •
        (x • pointLeftWedge i₀ a j (Finset.univ \ I) hJ (pointColumn i₀ a i))) := by
  have hn : i ∉ Finset.univ \ I := by simp [hi]
  rw [pointSortedColumnInsertion i₀ a j (Finset.univ \ I) hJ i hn]
  rw [← Int.cast_smul_eq_zsmul R]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, smul_smul]
  have hs := pointCechInsertionSign (R := R) I i j
  have hp : (-1 : R)^(((Finset.univ \ I).filter (· < i)).card) *
      (-1 : R)^(((Finset.univ \ I).filter (· < i)).card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  change _ • pointLeftWedge i₀ a j (Finset.univ \ I) hJ (pointColumn i₀ a i) = _
  rw [← neg_smul]
  congr 1
  calc
    _ = (((sgn i (I.erase i) : R) *
        (-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + i.val + (j+1))) *
          (-1 : R)^(((Finset.univ \ I).filter (· < i)).card)) * x := by ring
    _ = -((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + j) * x) := by
      rw [hs, neg_mul, mul_assoc, hp, mul_one, neg_mul]

/-- The actual finite Laplace numerator cancellation. The dependent face sum
uses i : I, so its ordered insertion proof is the actual membership proof.
No scalar or product equality is assumed. -/
theorem pointColumn_laplace (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hJ : (Finset.univ \ I).card = j)
    (X : Fin (N+1) → R) :
    (∑ i : I, ((sgn i.1 (I.erase i.1) : R) * X i.1) •
      ((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + i.1.val + (j+1)) •
        exteriorPower.ιMulti R (j+1) (fun r => pointColumn i₀ a
          ((insert i.1 (Finset.univ \ I)).orderEmbOfFin
            (by have hi := i.2; simp [Finset.mem_sdiff, hi, hJ]) r)))) +
      (-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + j) •
        pointLeftWedge i₀ a j (Finset.univ \ I) hJ
          (∑ i : Fin (N+1), X i • pointColumn i₀ a i) = 0 := by
  let l := pointLeftWedge i₀ a j (Finset.univ \ I) hJ
  have hsum : (∑ i : Fin (N+1), X i • l (pointColumn i₀ a i)) =
      ∑ i : I, X i.1 • l (pointColumn i₀ a i.1) := by
    rw [Finset.sum_coe_sort I (fun i => X i • l (pointColumn i₀ a i))]
    symm
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i hi hiI
    rw [show l (pointColumn i₀ a i) = 0 from
      pointLeftWedge_repeated i₀ a j (Finset.univ \ I) hJ i (by simp [hiI])]
    exact smul_zero _
  have hface :
      (∑ i : I, ((sgn i.1 (I.erase i.1) : R) * X i.1) •
        ((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + i.1.val + (j+1)) •
          exteriorPower.ιMulti R (j+1) (fun r => pointColumn i₀ a
            ((insert i.1 (Finset.univ \ I)).orderEmbOfFin
              (by have hi := i.2; simp [Finset.mem_sdiff, hi, hJ]) r)))) =
      -((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + j) •
        ∑ i : I, X i.1 • l (pointColumn i₀ a i.1)) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact pointColumn_face i₀ a j I hJ i.1 i.2 (X i.1)
  rw [hface, ← hsum]
  change -(_ • ∑ i, X i • l (pointColumn i₀ a i)) +
    _ • l (∑ i, X i • pointColumn i₀ a i) = 0
  rw [map_sum]
  simp only [map_smul]
  exact neg_add_cancel _

/-- The actual Cech face adds exactly its deleted coordinate to the
ordered complementary equation columns. -/
private theorem pointEraseComplement (I : Finset (Fin (N+1)))
    (i : Fin (N+1)) (hi : i ∈ I) :
    Finset.univ \ I.erase i = insert i (Finset.univ \ I) := by
  ext r
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
    Finset.mem_insert]
  tauto

private theorem pointEraseComplement_card (j : ℕ)
    (I : Finset (Fin (N+1))) (hJ : (Finset.univ \ I).card = j)
    (i : Fin (N+1)) (hi : i ∈ I) :
    (Finset.univ \ I.erase i).card = j+1 := by
  rw [pointEraseComplement I i hi]
  simp [hi, hJ]

/-- The scalar numerator of the actual total differential is zero.
Its horizontal term is the original recursive Koszul differential, not an
independent exterior differential and not a supplied product equality. -/
theorem pointEquation_numerator_closed (a : Fin N → R) (X : Fin (N+1) → R)
    (j : ℕ) (I : Finset (Fin (N+1)))
    (hJ : (Finset.univ \ I).card = j)
    (x : EquationTerm R N (j+1)) :
    (∑ i : I, (sgn i.1 (I.erase i.1) : R) * X i.1 *
      pointExteriorCoefficient i₀ a (j+1) (I.erase i.1)
        (pointEraseComplement_card j I hJ i.1 i.2) x) +
      pointExteriorCoefficient i₀ a j I hJ
        (equationDifferential (fun r => X (i₀.succAbove r) - a r * X i₀) j x) = 0 := by
  let aa : Fin N → R := a
  let ev := (LinearMap.flip (exteriorPower.pairingDual R (Fin N → R) (j+1)))
    (equationExteriorEquiv R N (j+1) x)
  have hF : (∑ i : Fin (N+1), X i • pointColumn i₀ aa i) =
      equationFunctional (fun r => X (i₀.succAbove r) - aa r * X i₀) := by
    simpa only [equationFunctional] using pointColumn_equations i₀ aa X

  have hface (i : I) :
      ev (((sgn i.1 (I.erase i.1) : R) * X i.1) •
        ((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + i.1.val + (j+1)) •
          exteriorPower.ιMulti R (j+1) (fun r => pointColumn i₀ aa
            ((insert i.1 (Finset.univ \ I)).orderEmbOfFin
              (by have hi := i.2; simp [Finset.mem_sdiff, hi, hJ]) r)))) =
        (sgn i.1 (I.erase i.1) : R) * X i.1 *
          pointExteriorCoefficient i₀ aa (j+1) (I.erase i.1)
            (pointEraseComplement_card j I hJ i.1 i.2) x := by
    have hn : i.1 ∉ Finset.univ \ I := by simp [i.2]
    simp only [map_smul, pointExteriorCoefficient, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearMap.comp_apply, pointEraseComplement I i.1 i.2,
      Finset.sum_insert hn, smul_eq_mul, ev, LinearMap.flip_apply]
    congr 2
    ring
  have hhor :
      ev ((-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + j) •
        pointLeftWedge i₀ aa j (Finset.univ \ I) hJ
          (∑ i : Fin (N+1), X i • pointColumn i₀ aa i)) =
      pointExteriorCoefficient i₀ aa j I hJ
        (equationDifferential (fun r => X (i₀.succAbove r) - aa r * X i₀) j x) := by
    rw [map_smul, hF]
    change (-1 : R)^((∑ r ∈ Finset.univ \ I, r.val) + j) •
      exteriorPower.pairingDual R (Fin N → R) (j+1)
        (exteriorPower.ιMulti R (j+1)
          (Fin.cons (equationFunctional (fun r => X (i₀.succAbove r) - aa r * X i₀))
            (fun k => pointColumn i₀ aa ((Finset.univ \ I).orderEmbOfFin hJ k))))
        (equationExteriorEquiv R N (j+1) x) = _
    rw [← ArithCoh.Faltings.RRPointLaurent.pointPairing_equationDifferential]
    rfl
  have h := congrArg ev (pointColumn_laplace i₀ aa j I hJ X)
  rw [map_add, hhor, map_zero] at h
  simp only [map_sum] at h
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => hface i)
  rw [hsum] at h
  exact h

/-- The original Cech face denominator equals X_i times the denominator
on its actual larger intersection. This is equality of the fixed Laurent
monomials, not a newly selected representative. -/
theorem pointLaurent_face_denominator (I : Finset (Fin (N+1)))
    (i : Fin (N+1)) (hi : i ∈ I) (c : R) :
    (AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) i (1 : ℤ)) (1 : R)) *
      AddMonoidAlgebra.single (inverseOpenExponent I) c =
      AddMonoidAlgebra.single (inverseOpenExponent (I.erase i)) c := by
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  apply congrArg (fun e => AddMonoidAlgebra.single e c)
  funext k
  by_cases hk : k = i
  · subst k
    simp [inverseOpenExponent, hi]
  · simp [inverseOpenExponent, Pi.single_apply, hk, Ne.symm hk]

/-- Literal homogeneous coordinate in the original Laurent ring. -/
private def pointLaurentX (i : Fin (N+1)) :
    AddMonoidAlgebra R (Fin (N+1) → ℤ) :=
  AddMonoidAlgebra.single (Pi.single (M := fun _ => ℤ) i (1 : ℤ)) (1 : R)

/-- The SAME point numerator and denominator after coefficient extension
from the ground field to the original Laurent ring. Its restriction to the
polynomial resolution is the next actual coefficient-map application. -/
def pointLocalizedEntry (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hI : (Finset.univ \ I).card = j)
    (x : EquationTerm (AddMonoidAlgebra R (Fin (N+1) → ℤ)) N j) :
    AddMonoidAlgebra R (Fin (N+1) → ℤ) :=
  AddMonoidAlgebra.single (inverseOpenExponent I) (1 : R) *
    pointExteriorCoefficient i₀
      (fun r => algebraMap R (AddMonoidAlgebra R (Fin (N+1) → ℤ)) (a r)) j I hI x

/-- Actual Laurent cancellation: Cech faces plus the original point
Koszul differential, with the total-degree-N horizontal sign +1.
No equality of products or representatives is a hypothesis. -/
theorem pointLocalizedEntry_differential (a : Fin N → R) (j : ℕ)
    (I : Finset (Fin (N+1))) (hI : (Finset.univ \ I).card = j)
    (x : EquationTerm (AddMonoidAlgebra R (Fin (N+1) → ℤ)) N (j+1)) :
    (∑ i : I, (sgn i.1 (I.erase i.1) : AddMonoidAlgebra R (Fin (N+1) → ℤ)) *
      pointLocalizedEntry i₀ a (j+1) (I.erase i.1)
        (pointEraseComplement_card j I hI i.1 i.2) x) +
      pointLocalizedEntry i₀ a j I hI
        (equationDifferential
          (fun r => pointLaurentX (R := R) (i₀.succAbove r) -
            algebraMap R (AddMonoidAlgebra R (Fin (N+1) → ℤ)) (a r) *
              pointLaurentX (R := R) i₀) j x) = 0 := by
  let A := AddMonoidAlgebra R (Fin (N+1) → ℤ)
  let aa : Fin N → A := fun r => algebraMap R A (a r)
  let X : Fin (N+1) → A := pointLaurentX
  let D : A := AddMonoidAlgebra.single (inverseOpenExponent I) (1 : R)
  have hnum := pointEquation_numerator_closed i₀ aa X j I hI x
  have h := congrArg (fun z : A => D * z) hnum
  simp only [] at h
  rw [mul_add, Finset.mul_sum, mul_zero] at h
  have hface (i : I) :
      D * ((sgn i.1 (I.erase i.1) : A) * X i.1 *
        pointExteriorCoefficient i₀ aa (j+1) (I.erase i.1)
          (pointEraseComplement_card j I hI i.1 i.2) x) =
      (sgn i.1 (I.erase i.1) : A) *
        pointLocalizedEntry i₀ a (j+1) (I.erase i.1)
          (pointEraseComplement_card j I hI i.1 i.2) x := by
    have hd : X i.1 * D = AddMonoidAlgebra.single (inverseOpenExponent (I.erase i.1)) (1 : R) :=
      pointLaurent_face_denominator I i.1 i.2 1
    dsimp only [pointLocalizedEntry]
    rw [← hd]
    ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => hface i)
  rw [hsum] at h
  exact h

/- NEXT SOURCE FRONTIER: pointLocalizedEntry_differential i₀ is an explicit
SOURCE proof of the actual Laurent numerator/denominator cancellation. The
next exact application restricts these entries along the original
polynomial coefficient map and the chosen actual equation-term basis to
s3bPolyData. The original point Yoneda/roof class still must be attached;
no global closedness, trace value, or support-duality premise is asserted. -/
end ArithCoh.Faltings.RRIndexedPointLaurent
