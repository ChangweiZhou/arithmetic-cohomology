module

public import RequestProject.PNSerreDuality.CechCohomology
public import RequestProject.BaseLinear.SchemeAction

/-! The literal low-degree comparison between finite-set alternating Čech cochains
and ordered Čech cochains. Repeated indices are zero, reversed pairs carry a
minus sign, and no division (in particular no division by two) is used. -/

@[expose] public section
noncomputable section
open CategoryTheory Opposite TopologicalSpace Finset
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.SheafCoh ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

theorem exists_ordered_pair {ι : Type} [LinearOrder ι]
    (I : Finset ι) (h : I.card = 2) : ∃ i j, i < j ∧ I = {i, j} := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, rfl⟩
  · exact ⟨j, i, h, pair_comm i j⟩

theorem exists_ordered_triple {ι : Type} [LinearOrder ι]
    (I : Finset ι) (h : I.card = 3) : ∃ i j k, i < j ∧ j < k ∧ I = {i, j, k} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne hab with hab | hab <;>
    rcases lt_or_gt_of_ne hac with hac | hac <;>
    rcases lt_or_gt_of_ne hbc with hbc | hbc
  · exact ⟨a, b, c, hab, hbc, rfl⟩
  · exact ⟨a, c, b, hac, hbc, by ext; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact (lt_asymm hac (hab.trans hbc)).elim
  · exact ⟨c, a, b, hac, hab, by ext; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact ⟨b, a, c, hab, hac, by ext; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact (lt_asymm hac (hbc.trans hab)).elim
  · exact ⟨b, c, a, hbc, hac, by ext; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact ⟨c, b, a, hbc, hab, by ext; simp only [mem_insert, mem_singleton]; tauto⟩

/-- The unchanged alternating differential on a strictly increasing triple. -/
theorem alternating_d_triple {ι : Type} [LinearOrder ι]
    {R : Type} [CommRing R] (S : System.{0,0,0} ι R)
    (c : S.Cochain) {i j k : ι} (hij : i < j) (hjk : j < k) :
    S.d c {i, j, k} = S.ρ (by simp) (c {j, k}) -
      S.ρ (by simp) (c {i, k}) + S.ρ (by simp) (c {i, j}) := by
  have hik := hij.trans hjk
  have hi : i ∉ ({j, k} : Finset ι) := by simp [hij.ne, hik.ne]
  have hj : j ∉ ({k} : Finset ι) := by simp [hjk.ne]
  have e₁ : ({i, j, k} : Finset ι).erase i = {j, k} := erase_insert hi
  have e₂ : ({i, j, k} : Finset ι).erase j = {i, k} := by
    simp [erase_insert_of_ne hij.ne, erase_insert hj]
  have e₃ : ({i, j, k} : Finset ι).erase k = {i, j} := by
    simp [erase_insert_of_ne hik.ne, erase_insert_of_ne hjk.ne]
  rw [System.d_apply, sum_insert hi, sum_insert hj, sum_singleton]
  rw [System.ρ_congr (S := S) e₁ _ (by simp) c,
    System.ρ_congr (S := S) e₂ _ (by simp) c,
    System.ρ_congr (S := S) e₃ _ (by simp) c, e₁, e₂, e₃]
  have s₁ : sgn i ({j, k} : Finset ι) = 1 := by
    simp [sgn, filter_insert, filter_singleton, not_lt.mpr hij.le, not_lt.mpr hik.le]
  have s₂ : sgn j ({i, k} : Finset ι) = -1 := by
    simp [sgn, filter_insert, filter_singleton, hij, not_lt.mpr hjk.le]
  have s₃ : sgn k ({i, j} : Finset ι) = 1 := by
    simp [sgn, filter_insert, filter_singleton, hik, hjk, hij.ne]
  rw [s₁, s₂, s₃]
  simp only [one_smul, neg_smul]
  abel

section Comparison
variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
  {R : Type} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
  (ρ : SheafRAction R F) (O : OpenSys X ι)

abbrev singletonOpens (i : ι) : Opens X := O.O {i}

theorem open_pair (i j : ι) :
    O.O {i, j} = singletonOpens O i ⊓ singletonOpens O j := by
  rw [insert_eq, O.union]

theorem open_triple (i j k : ι) :
    O.O {i, j, k} = singletonOpens O i ⊓ singletonOpens O j ⊓ singletonOpens O k := by
  rw [insert_eq, O.union, open_pair]
  exact (inf_assoc _ _ _).symm

def pairRestrict {V : Opens X} (i j : ι)
    (hi : V ≤ singletonOpens O i) (hj : V ≤ singletonOpens O j) :
    RSec ρ (O.O {i, j}) →ₗ[R] RSec ρ V :=
  rres ρ (by rw [open_pair]; exact le_inf hi hj)

/-- Signed evaluation on an ordered pair, restricted to any smaller open. -/
def alternatingPairEval (c : (baseCechSystem ρ O).Cochain)
    {V : Opens X} (i j : ι) (hi : V ≤ singletonOpens O i)
    (hj : V ≤ singletonOpens O j) : RSec ρ V :=
  if i < j then pairRestrict ρ O i j hi hj (c {i, j})
  else if j < i then -pairRestrict ρ O j i hj hi (c {j, i}) else 0

@[simp] theorem alternatingPairEval_diag (c : (baseCechSystem ρ O).Cochain)
    {V : Opens X} (i : ι) (hi : V ≤ singletonOpens O i) :
    alternatingPairEval ρ O c i i hi hi = 0 := by
  simp [alternatingPairEval]

theorem alternatingPairEval_swap (c : (baseCechSystem ρ O).Cochain)
    {V : Opens X} (i j : ι) (hi : V ≤ singletonOpens O i)
    (hj : V ≤ singletonOpens O j) :
    alternatingPairEval ρ O c j i hj hi = -alternatingPairEval ρ O c i j hi hj := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [alternatingPairEval, h, not_lt.mpr h.le]
  · simp [alternatingPairEval]
  · simp [alternatingPairEval, h, not_lt.mpr h.le]

theorem alternatingPairEval_restrict
    (c : (baseCechSystem ρ O).Cochain) {V V' : Opens X} (h : V' ≤ V)
    (i j : ι) (hi : V ≤ singletonOpens O i) (hj : V ≤ singletonOpens O j) :
    rres ρ h (alternatingPairEval ρ O c i j hi hj) =
      alternatingPairEval ρ O c i j (h.trans hi) (h.trans hj) := by
  unfold alternatingPairEval
  split_ifs <;> simp [pairRestrict, rres_apply, sres_sres]

theorem alternatingPairEval_triangle_sorted
    (c : baseCechCycles ρ O 2) {V : Opens X} {i j k : ι}
    (hij : i < j) (hjk : j < k)
    (hi : V ≤ singletonOpens O i) (hj : V ≤ singletonOpens O j)
    (hk : V ≤ singletonOpens O k) :
    alternatingPairEval ρ O c.val.val i j hi hj +
      alternatingPairEval ρ O c.val.val j k hj hk =
        alternatingPairEval ρ O c.val.val i k hi hk := by
  have hV : V ≤ O.O {i, j, k} := by
    rw [open_triple]; exact le_inf (le_inf hi hj) hk
  have h := congrArg (sres F hV) (congrFun (baseCechCycles_closed ρ O c) {i, j, k})
  rw [alternating_d_triple _ _ hij hjk] at h
  simp only [sys_ρ, map_add, map_sub, sres_sres, Pi.zero_apply, map_zero] at h
  have h' : pairRestrict ρ O j k hj hk (c.val.val {j, k}) -
      pairRestrict ρ O i k hi hk (c.val.val {i, k}) +
      pairRestrict ρ O i j hi hj (c.val.val {i, j}) = 0 := h
  simp only [alternatingPairEval, hij, hjk, hij.trans hjk, if_true]
  calc
    _ = (pairRestrict ρ O j k hj hk (c.val.val {j, k}) -
        pairRestrict ρ O i k hi hk (c.val.val {i, k}) +
        pairRestrict ρ O i j hi hj (c.val.val {i, j})) +
        pairRestrict ρ O i k hi hk (c.val.val {i, k}) := by abel
    _ = _ := by rw [h', zero_add]

theorem alternatingPairEval_triangle_lt
    (c : baseCechCycles ρ O 2) {V : Opens X} {i j : ι} (hij : i < j)
    (k : ι) (hi : V ≤ singletonOpens O i) (hj : V ≤ singletonOpens O j)
    (hk : V ≤ singletonOpens O k) :
    alternatingPairEval ρ O c.val.val i j hi hj +
      alternatingPairEval ρ O c.val.val j k hj hk =
        alternatingPairEval ρ O c.val.val i k hi hk := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact alternatingPairEval_triangle_sorted ρ O c hij hjk hi hj hk
  · simp
  · rcases lt_trichotomy i k with hik | rfl | hki
    · have h := alternatingPairEval_triangle_sorted ρ O c hik hkj hi hk hj
      rw [alternatingPairEval_swap ρ O c.val.val k j hk hj]
      rw [← h]
      abel
    · rw [alternatingPairEval_swap ρ O c.val.val i j hi hj]
      simp
    · have h := alternatingPairEval_triangle_sorted ρ O c hki hij hk hi hj
      rw [alternatingPairEval_swap ρ O c.val.val k j hk hj,
        alternatingPairEval_swap ρ O c.val.val k i hk hi]
      rw [← h]
      abel

theorem alternatingPairEval_triangle
    (c : baseCechCycles ρ O 2) {V : Opens X} (i j k : ι)
    (hi : V ≤ singletonOpens O i) (hj : V ≤ singletonOpens O j)
    (hk : V ≤ singletonOpens O k) :
    alternatingPairEval ρ O c.val.val i j hi hj +
      alternatingPairEval ρ O c.val.val j k hj hk =
        alternatingPairEval ρ O c.val.val i k hi hk := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact alternatingPairEval_triangle_lt ρ O c hij k hi hj hk
  · simp
  · have h := alternatingPairEval_triangle_lt ρ O c hji k hj hi hk
    rw [alternatingPairEval_swap ρ O c.val.val j i hj hi]
    rw [← h]
    abel

/-- The actual signed-pair map from alternating cycles to ordered cocycles. -/
def alternatingToOrderedOne : baseCechCycles ρ O 2 →ₗ[R]
    RZ1 ρ (singletonOpens O) where
  toFun c := ⟨fun i j => alternatingPairEval ρ O c.val.val i j inf_le_left inf_le_right, by
    change cechD1 F (singletonOpens O) _ = 0
    ext i j k
    simp only [cechD1_apply, Pi.zero_apply]
    change (rres ρ (triple_le₁₂ (singletonOpens O) i j k)
        (alternatingPairEval ρ O c.val.val i j inf_le_left inf_le_right) +
      rres ρ (triple_le₂₃ (singletonOpens O) i j k)
        (alternatingPairEval ρ O c.val.val j k inf_le_left inf_le_right) -
      rres ρ (triple_le₁₃ (singletonOpens O) i j k)
        (alternatingPairEval ρ O c.val.val i k inf_le_left inf_le_right) :
      RSec ρ (singletonOpens O i ⊓ singletonOpens O j ⊓ singletonOpens O k)) = 0
    rw [alternatingPairEval_restrict, alternatingPairEval_restrict,
      alternatingPairEval_restrict]
    exact sub_eq_zero.mpr (alternatingPairEval_triangle ρ O c i j k _ _ _)⟩
  map_add' c d := by
    apply Subtype.ext
    funext i j
    change alternatingPairEval ρ O (c.val.val + d.val.val) i j inf_le_left inf_le_right =
      alternatingPairEval ρ O c.val.val i j inf_le_left inf_le_right +
        alternatingPairEval ρ O d.val.val i j inf_le_left inf_le_right
    simp only [alternatingPairEval]
    split_ifs <;> simp [map_add, neg_add, add_comm]
  map_smul' r c := by
    apply Subtype.ext
    funext i j
    change alternatingPairEval ρ O (r • c.val.val) i j inf_le_left inf_le_right =
      r • alternatingPairEval ρ O c.val.val i j inf_le_left inf_le_right
    simp only [alternatingPairEval]
    split_ifs <;> simp [map_smul, smul_neg]

/-- Zero-cochains are just their singleton entries. -/
def alternatingToOrderedZero : concentratedCochains (baseCechSystem ρ O) 1 →ₗ[R]
    RC0 ρ (singletonOpens O) where
  toFun c i := c.val {i}
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def singletonLift (b : RC0 ρ (singletonOpens O))
    (I : Finset ι) : RSec ρ (O.O I) :=
  if h : I.card = 1 then
    let hI : I.Nonempty := card_pos.mp (by omega)
    rres ρ (O.anti (singleton_subset_iff.mpr (I.min'_mem hI))) (b (I.min' hI))
  else 0

theorem singletonLift_singleton (b : RC0 ρ (singletonOpens O)) (i : ι) :
    singletonLift ρ O b {i} = b i := by
  simp only [singletonLift, card_singleton, dif_pos rfl, min'_singleton, rres_apply]
  exact sres_refl F _ _

def orderedToAlternatingZero : RC0 ρ (singletonOpens O) →ₗ[R]
    concentratedCochains (baseCechSystem ρ O) 1 where
  toFun b := ⟨singletonLift ρ O b, fun I hI => by simp [singletonLift, hI]⟩
  map_add' b c := by
    apply Subtype.ext
    funext I
    change singletonLift ρ O (b + c) I = singletonLift ρ O b I + singletonLift ρ O c I
    simp only [singletonLift]
    split_ifs <;> simp [map_add]
  map_smul' r b := by
    apply Subtype.ext
    funext I
    change singletonLift ρ O (r • b) I = r • singletonLift ρ O b I
    simp only [singletonLift]
    split_ifs <;> simp [map_smul]

/-- The singleton maps are strict linear inverses. -/
def alternatingOrderedZeroEquiv : concentratedCochains (baseCechSystem ρ O) 1 ≃ₗ[R]
    RC0 ρ (singletonOpens O) where
  __ := alternatingToOrderedZero ρ O
  invFun := orderedToAlternatingZero ρ O
  left_inv c := by
    apply Subtype.ext
    funext I
    by_cases hI : I.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hI
      exact singletonLift_singleton ρ O _ i
    · change (orderedToAlternatingZero ρ O (alternatingToOrderedZero ρ O c)).val I = c.val I
      rw [(orderedToAlternatingZero ρ O _).property I hI, c.property I hI]
  right_inv b := funext (singletonLift_singleton ρ O b)

/-- Restrict the ordered cocycle equation to any common smaller open. -/
theorem orderedCocycle_at (z : RZ1 ρ (singletonOpens O)) {V : Opens X}
    (i j k : ι) (hi : V ≤ singletonOpens O i) (hj : V ≤ singletonOpens O j)
    (hk : V ≤ singletonOpens O k) :
    rres ρ (le_inf hi hj) (z.val i j) + rres ρ (le_inf hj hk) (z.val j k) =
      rres ρ (le_inf hi hk) (z.val i k) := by
  have h := congrArg (sres F (le_inf (le_inf hi hj) hk))
    ((mem_cechZ1 _).mp z.property i j k)
  simpa only [map_add, sres_sres, rres_apply] using h

/-- Diagonals vanish from the ordered cocycle relation, even with torsion. -/
theorem orderedCocycle_diag (z : RZ1 ρ (singletonOpens O)) (i : ι) :
    z.val i i = 0 := cocycle_diag ((mem_cechZ1 _).mp z.property) i

/-- Antisymmetry is a cocycle identity; no cancellation by two is used. -/
theorem orderedCocycle_swap (z : RZ1 ρ (singletonOpens O)) {V : Opens X}
    (i j : ι) (hi : V ≤ singletonOpens O i) (hj : V ≤ singletonOpens O j) :
    rres ρ (le_inf hj hi) (z.val j i) = -rres ρ (le_inf hi hj) (z.val i j) := by
  have h := orderedCocycle_at ρ O z i j i hi hj hi
  rw [orderedCocycle_diag ρ O z i, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

def orderedPairLift (z : RC1 ρ (singletonOpens O)) (I : Finset ι) :
    RSec ρ (O.O I) :=
  if h : I.card = 2 then
    let hI : I.Nonempty := card_pos.mp (by omega)
    rres ρ (le_inf (O.anti (singleton_subset_iff.mpr (I.min'_mem hI)))
      (O.anti (singleton_subset_iff.mpr (I.max'_mem hI))))
      (z (I.min' hI) (I.max' hI))
  else 0

theorem orderedPairLift_conc (z : RC1 ρ (singletonOpens O)) :
    (baseCechSystem ρ O).Conc 2 (orderedPairLift ρ O z) := by
  intro I hI
  simp [orderedPairLift, hI]

theorem orderedPairLift_restrict (z : RC1 ρ (singletonOpens O))
    {V : Opens X} {i j : ι} (hij : i < j)
    (hi : V ≤ singletonOpens O i) (hj : V ≤ singletonOpens O j) :
    pairRestrict ρ O i j hi hj (orderedPairLift ρ O z {i, j}) =
      rres ρ (le_inf hi hj) (z i j) := by
  rw [orderedPairLift, dif_pos (card_pair hij.ne)]
  simp only [pairRestrict, rres_apply, sres_sres]
  have key : ∀ (a b : ι) (h : V ≤ singletonOpens O a ⊓ singletonOpens O b),
      a = i → b = j → rres ρ h (z a b) = rres ρ (le_inf hi hj) (z i j) := by
    intro a b h ha hb
    subst a
    subst b
    rfl
  exact key _ _ _ ((min'_pair i j).trans (min_eq_left hij.le))
    ((max'_pair i j).trans (max_eq_right hij.le))

theorem orderedPairLift_closed (z : RZ1 ρ (singletonOpens O)) :
    (baseCechSystem ρ O).d (orderedPairLift ρ O z.val) = 0 := by
  funext I
  by_cases hI : I.card = 3
  · obtain ⟨i, j, k, hij, hjk, rfl⟩ := exists_ordered_triple I hI
    rw [alternating_d_triple _ _ hij hjk]
    have hi : O.O {i, j, k} ≤ singletonOpens O i := O.anti (by simp)
    have hj : O.O {i, j, k} ≤ singletonOpens O j := O.anti (by simp)
    have hk : O.O {i, j, k} ≤ singletonOpens O k := O.anti (by simp)
    change pairRestrict ρ O j k hj hk _ - pairRestrict ρ O i k hi hk _ +
      pairRestrict ρ O i j hi hj _ = 0
    rw [orderedPairLift_restrict ρ O _ hjk, orderedPairLift_restrict ρ O _ (hij.trans hjk),
      orderedPairLift_restrict ρ O _ hij]
    have h := orderedCocycle_at ρ O z i j k hi hj hk
    rw [← h]
    abel
  · exact (orderedPairLift_conc ρ O z.val).d I hI

/-- The reverse map takes increasing pairs and zero-extends away from cardinality two. -/
def orderedToAlternatingOne : RZ1 ρ (singletonOpens O) →ₗ[R]
    baseCechCycles ρ O 2 where
  toFun z := ⟨⟨orderedPairLift ρ O z.val, orderedPairLift_conc ρ O z.val⟩,
    Subtype.ext (orderedPairLift_closed ρ O z)⟩
  map_add' z w := by
    apply Subtype.ext
    apply Subtype.ext
    funext I
    change orderedPairLift ρ O (z.val + w.val) I =
      orderedPairLift ρ O z.val I + orderedPairLift ρ O w.val I
    simp only [orderedPairLift]
    split_ifs <;> simp [map_add]
  map_smul' r z := by
    apply Subtype.ext
    apply Subtype.ext
    funext I
    change orderedPairLift ρ O (r • z.val) I = r • orderedPairLift ρ O z.val I
    simp only [orderedPairLift]
    split_ifs <;> simp [map_smul]

theorem ordered_alternating_one_right (z : RZ1 ρ (singletonOpens O)) :
    alternatingToOrderedOne ρ O (orderedToAlternatingOne ρ O z) = z := by
  apply Subtype.ext
  funext i j
  change alternatingPairEval ρ O (orderedPairLift ρ O z.val) i j inf_le_left inf_le_right = z.val i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [alternatingPairEval, hij, if_true]
    rw [orderedPairLift_restrict ρ O _ hij]
    exact sres_refl F _ _
  · rw [alternatingPairEval_diag, orderedCocycle_diag]
  · simp only [alternatingPairEval, not_lt.mpr hji.le, if_false, hji, if_true]
    rw [orderedPairLift_restrict ρ O _ hji,
      orderedCocycle_swap ρ O z i j inf_le_left inf_le_right, neg_neg]
    exact sres_refl F _ _

theorem ordered_alternating_one_left (c : baseCechCycles ρ O 2) :
    orderedToAlternatingOne ρ O (alternatingToOrderedOne ρ O c) = c := by
  apply Subtype.ext
  apply Subtype.ext
  funext I
  by_cases hI : I.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := exists_ordered_pair I hI
    have hi : O.O {i, j} ≤ singletonOpens O i := O.anti (by simp)
    have hj : O.O {i, j} ≤ singletonOpens O j := O.anti (by simp)
    have h := orderedPairLift_restrict ρ O (alternatingToOrderedOne ρ O c).val hij hi hj
    change sres F _ (orderedPairLift ρ O (alternatingToOrderedOne ρ O c).val {i, j}) = _ at h
    rw [sres_refl] at h
    change orderedPairLift ρ O (alternatingToOrderedOne ρ O c).val {i, j} = c.val.val {i, j}
    rw [h]
    change rres ρ (le_inf hi hj)
      (alternatingPairEval ρ O c.val.val i j inf_le_left inf_le_right) = c.val.val {i, j}
    rw [alternatingPairEval_restrict]
    simp only [alternatingPairEval, hij, if_true, pairRestrict, rres_apply]
    exact sres_refl F _ _
  · exact (orderedPairLift_conc ρ O _ I hI).trans (c.val.property I hI).symm

/-- A genuine equivalence of the original two cycle submodules. -/
def alternatingOrderedOneEquiv : baseCechCycles ρ O 2 ≃ₗ[R]
    RZ1 ρ (singletonOpens O) where
  __ := alternatingToOrderedOne ρ O
  invFun := orderedToAlternatingOne ρ O
  left_inv := ordered_alternating_one_left ρ O
  right_inv := ordered_alternating_one_right ρ O

/-- The two original differentials agree under singleton and signed-pair evaluation. -/
theorem alternating_ordered_boundary
    (b : concentratedCochains (baseCechSystem ρ O) 1) :
    cechD0ZR ρ (singletonOpens O) (alternatingOrderedZeroEquiv ρ O b) =
      alternatingOrderedOneEquiv ρ O (baseCechBoundary ρ O 1 b) := by
  apply Subtype.ext
  funext i j
  change sres F inf_le_right (b.val {j}) - sres F inf_le_left (b.val {i}) =
    alternatingPairEval ρ O ((baseCechSystem ρ O).d b.val) i j inf_le_left inf_le_right
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [alternatingPairEval, hij, if_true]
    rw [System.d_pair (baseCechSystem ρ O) b.val hij]
    simp only [pairRestrict, rres_apply, map_sub]
    change _ = sres F _ (sres F _ _) - sres F _ (sres F _ _)
    simp only [sres_sres]
  · simp
  · simp only [alternatingPairEval, not_lt.mpr hji.le, if_false, hji, if_true]
    rw [System.d_pair (baseCechSystem ρ O) b.val hji]
    simp only [pairRestrict, rres_apply, map_sub]
    change _ = -(sres F _ (sres F _ _) - sres F _ (sres F _ _))
    simp only [sres_sres]
    abel

/-- The actual convention-changing chain map. -/
def alternatingToOrdered : TwoTermHom (baseCechBoundary ρ O 1)
    (cechD0ZR ρ (singletonOpens O)) where
  f0 := (alternatingOrderedZeroEquiv ρ O).toLinearMap
  f1 := (alternatingOrderedOneEquiv ρ O).toLinearMap
  comm := LinearMap.ext (alternating_ordered_boundary ρ O)

/-- Its actual inverse, given by singleton and increasing-pair insertion. -/
def orderedToAlternating : TwoTermHom (cechD0ZR ρ (singletonOpens O))
    (baseCechBoundary ρ O 1) where
  f0 := (alternatingOrderedZeroEquiv ρ O).symm.toLinearMap
  f1 := (alternatingOrderedOneEquiv ρ O).symm.toLinearMap
  comm := by
    apply LinearMap.ext
    intro b
    apply (alternatingOrderedOneEquiv ρ O).injective
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using
      (alternating_ordered_boundary ρ O ((alternatingOrderedZeroEquiv ρ O).symm b)).symm

/-- Both inverses hold on the original chain groups, before taking homology. -/
theorem orderedToAlternating_comp_alternatingToOrdered :
    (orderedToAlternating ρ O).comp (alternatingToOrdered ρ O) =
      TwoTermHom.id (baseCechBoundary ρ O 1) := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    intro x
    exact (alternatingOrderedZeroEquiv ρ O).symm_apply_apply x
  · apply LinearMap.ext
    intro x
    exact (alternatingOrderedOneEquiv ρ O).symm_apply_apply x

theorem alternatingToOrdered_comp_orderedToAlternating :
    (alternatingToOrdered ρ O).comp (orderedToAlternating ρ O) =
      TwoTermHom.id (cechD0ZR ρ (singletonOpens O)) := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    intro x
    exact (alternatingOrderedZeroEquiv ρ O).apply_symm_apply x
  · apply LinearMap.ext
    intro x
    exact (alternatingOrderedOneEquiv ρ O).apply_symm_apply x

/-- Packaged for finite-projective-model and determinant transport consumers. -/
def alternatingOrderedHomotopyEquiv : TwoTermHomotopyEquiv (baseCechBoundary ρ O 1)
    (cechD0ZR ρ (singletonOpens O)) where
  hom := alternatingToOrdered ρ O
  inv := orderedToAlternating ρ O
  homInvId := by
    rw [orderedToAlternating_comp_alternatingToOrdered]
    exact TwoTermHomotopy.refl _
  invHomId := by
    rw [alternatingToOrdered_comp_orderedToAlternating]
    exact TwoTermHomotopy.refl _

theorem alternatingToOrdered_isQuasiIso : IsQuasiIso (alternatingToOrdered ρ O) :=
  (alternatingOrderedHomotopyEquiv ρ O).isQuasiIso

theorem orderedToAlternating_isQuasiIso : IsQuasiIso (orderedToAlternating ρ O) :=
  (alternatingOrderedHomotopyEquiv ρ O).symm.isQuasiIso

end Comparison
end ArithCoh.SerreLambda
