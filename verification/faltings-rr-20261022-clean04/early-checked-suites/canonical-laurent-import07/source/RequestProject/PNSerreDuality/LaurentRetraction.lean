module

public import RequestProject.PNSerreDuality.LaurentComplex
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Int.Interval

/-!
# The Laurent Čech complex retracts onto its cohomology

For `N ≥ 1` the Laurent Čech complex `laurentCx R N n` (the Čech complex of `O(n)` on `ℙᴺ_R`
in Laurent coordinates) is homotopy equivalent to its "harmonic" subcomplex, which has zero
differential and is concentrated in degrees `0` and `N`:

* degree `0`: the constant cochains with value a homogeneous polynomial of degree `n`
  (span of the monomials `X^β`, `β ≥ 0`, `|β| = n`);
* degree `N`: the top cochains whose only component is a Laurent sum of monomials `X^α` with
  all `α_i < 0`, `|α| = n`.

The projection takes the global section `(h c)_∅` in degree `0` and the all-negative part of the
top component in degree `N`; the homotopy is the existing explicit contracting homotopy `h`
(inserting the least index outside `Neg(α)`), switched off in degrees `≤ 0`. This is
`laurentRetraction`, an actual `HomotopyEquiv`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### The contracting homotopy is linear -/

lemma hCoeff_add (c c' : (constSys (Fin (N + 1)) R).Cochain) (I : Finset (Fin (N + 1)))
    (a : Fin (N + 1) → ℤ) : hCoeff (c + c') I a = hCoeff c I a + hCoeff c' I a := by
  unfold hCoeff
  split_ifs with h
  · rw [System.cone_add]
    exact Finsupp.add_apply _ _ _
  · rw [add_zero]

lemma hCoeff_smul (r : R) (c : (constSys (Fin (N + 1)) R).Cochain) (I : Finset (Fin (N + 1)))
    (a : Fin (N + 1) → ℤ) : hCoeff (r • c) I a = r * hCoeff c I a := by
  unfold hCoeff
  split_ifs with h
  · rw [System.cone_smul]
    exact Finsupp.smul_apply _ _ _
  · rw [mul_zero]

variable (R N) in
/-- The explicit contracting homotopy as a linear map. -/
def homotopyLin : (constSys (Fin (N + 1)) R).Cochain →ₗ[R] (constSys (Fin (N + 1)) R).Cochain where
  toFun := homotopy
  map_add' c c' := by
    funext I
    ext a
    exact hCoeff_add c c' I a
  map_smul' r c := by
    funext I
    ext a
    exact hCoeff_smul r c I a

@[simp] lemma homotopyLin_apply (c : (constSys (Fin (N + 1)) R).Cochain) :
    homotopyLin R N c = homotopy c := rfl

lemma homotopy_zero : homotopy (0 : (constSys (Fin (N + 1)) R).Cochain) = 0 :=
  (homotopyLin R N).map_zero

lemma d_homotopy_coeff_of_neg (c : (constSys (Fin (N + 1)) R).Cochain) (J : Finset (Fin (N + 1)))
    (a : Fin (N + 1) → ℤ) (ha : ¬ (pos a).Nonempty) :
    (constSys (Fin (N + 1)) R).d (homotopy c) J a = 0 := by
  rw [d_coeff]
  exact sum_eq_zero fun i _ => by rw [homotopy_coeff_of_neg c _ a ha, smul_zero]

/-- An admissible coefficient on an all-negative monomial lives only in the top component. -/
lemma coeff_eq_zero_of_neg {n : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain} (hc : AdmC n c)
    {J : Finset (Fin (N + 1))} (hJ : J ≠ univ) {a : Fin (N + 1) → ℤ} (ha : ¬ (pos a).Nonempty) :
    c J a = 0 := by
  by_contra hne
  have hsub := (hc J a (Finsupp.mem_support_iff.2 hne)).2
  rw [(neg_eq_univ_iff a).2 ha, univ_subset_iff] at hsub
  exact hJ hsub

/-! ### Constant and top cochains -/

/-- The cochain with the same value `p` on every singleton (the Čech cochain of a global
section). -/
def constC (p : L (Fin (N + 1)) R) : (constSys (Fin (N + 1)) R).Cochain :=
  fun I => if I.card = 1 then p else 0

/-- The cochain supported on the top index set `univ`. -/
def topC (q : L (Fin (N + 1)) R) : (constSys (Fin (N + 1)) R).Cochain :=
  fun I => if I = univ then q else 0

variable (R N) in
/-- `constC` as a linear map. -/
def constCLin : L (Fin (N + 1)) R →ₗ[R] (constSys (Fin (N + 1)) R).Cochain where
  toFun := constC
  map_add' p q := by
    funext I
    change (if I.card = 1 then p + q else 0) = (if I.card = 1 then p else 0) +
      (if I.card = 1 then q else 0)
    split_ifs <;> simp
  map_smul' r p := by
    funext I
    change (if I.card = 1 then r • p else 0) = r • (if I.card = 1 then p else 0)
    split_ifs <;> simp

variable (R N) in
/-- `topC` as a linear map. -/
def topCLin : L (Fin (N + 1)) R →ₗ[R] (constSys (Fin (N + 1)) R).Cochain where
  toFun := topC
  map_add' p q := by
    funext I
    change (if I = univ then p + q else 0) = (if I = univ then p else 0) +
      (if I = univ then q else 0)
    split_ifs <;> simp
  map_smul' r p := by
    funext I
    change (if I = univ then r • p else 0) = r • (if I = univ then p else 0)
    split_ifs <;> simp

@[simp] lemma constCLin_apply (p : L (Fin (N + 1)) R) : constCLin R N p = constC p := rfl
@[simp] lemma topCLin_apply (q : L (Fin (N + 1)) R) : topCLin R N q = topC q := rfl

lemma constC_singleton (p : L (Fin (N + 1)) R) (i : Fin (N + 1)) : constC p {i} = p := by
  simp [constC]

lemma topC_univ (q : L (Fin (N + 1)) R) : topC q univ = q := by
  simp [topC]

lemma constC_injective : Function.Injective (constC : L (Fin (N + 1)) R → _) := by
  intro p q h
  have := congrFun h {0}
  rwa [constC_singleton, constC_singleton] at this

lemma topC_injective : Function.Injective (topC : L (Fin (N + 1)) R → _) := by
  intro p q h
  have := congrFun h univ
  rwa [topC_univ, topC_univ] at this

/-- A global-section cochain is a cocycle. -/
theorem d_constC (p : L (Fin (N + 1)) R) : (constSys (Fin (N + 1)) R).d (constC p) = 0 := by
  funext J
  by_cases hJ : J.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hJ
    rcases lt_or_gt_of_ne hij with h | h
    · rw [System.d_pair _ _ h]
      simp [constC_singleton]
    · rw [pair_comm, System.d_pair _ _ h]
      simp [constC_singleton]
  · rw [System.d_apply]
    refine sum_eq_zero fun i hi => ?_
    have : (J.erase i).card ≠ 1 := by
      rw [card_erase_of_mem hi]
      have := card_pos.2 ⟨i, hi⟩
      omega
    simp [constC, this]

/-- A top cochain is a cocycle. -/
theorem d_topC (q : L (Fin (N + 1)) R) : (constSys (Fin (N + 1)) R).d (topC q) = 0 := by
  funext J
  rw [System.d_apply]
  refine sum_eq_zero fun i hi => ?_
  have : J.erase i ≠ univ := fun h => by
    have := mem_univ i
    rw [← h] at this
    exact notMem_erase i J this
  simp [topC, this]

/-- A cochain concentrated on the empty index set has differential the constant cochain of its
value. -/
lemma d_of_conc_empty {b : (constSys (Fin (N + 1)) R).Cochain}
    (hb : ∀ I : Finset (Fin (N + 1)), I ≠ ∅ → b I = 0) :
    (constSys (Fin (N + 1)) R).d b = constC (b ∅) := by
  funext J
  rw [System.d_apply]
  by_cases hJ : J.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.1 hJ
    rw [sum_singleton]
    change sgn i (({i} : Finset (Fin (N + 1))).erase i) •
      b (({i} : Finset (Fin (N + 1))).erase i) = _
    rw [erase_singleton, sgn_empty, one_smul, constC_singleton]
  · rw [show constC (b ∅) J = 0 by simp [constC, hJ]]
    refine sum_eq_zero fun i hi => ?_
    have : J.erase i ≠ ∅ := by
      intro h
      apply hJ
      have := card_erase_of_mem hi
      rw [h, card_empty] at this
      have := card_pos.2 ⟨i, hi⟩
      omega
    rw [hb _ this, map_zero, smul_zero]

/-! ### Monomial index sets -/

/-- The reflection `α ↦ -𝟙 - α` of exponent vectors. -/
def reflect (α : Fin (N + 1) → ℤ) : Fin (N + 1) → ℤ := fun i => -1 - α i

@[simp] lemma reflect_reflect (α : Fin (N + 1) → ℤ) : reflect (reflect α) = α := by
  funext i
  simp [reflect]

lemma reflect_injective : Function.Injective (reflect : (Fin (N + 1) → ℤ) → _) :=
  fun α β h => by rw [← reflect_reflect α, h, reflect_reflect]

lemma sum_reflect (α : Fin (N + 1) → ℤ) : ∑ i, reflect α i = -(N : ℤ) - 1 - ∑ i, α i := by
  simp only [reflect, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  simp
  ring

lemma add_eq_topExp_iff (α β : Fin (N + 1) → ℤ) : α + β = topExp N ↔ α = reflect β := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, topExp] at this
    simp only [reflect]
    omega
  · rintro rfl
    funext i
    simp [reflect, topExp]

variable (N) in
/-- The exponents of the degree-`n` monomials `X^β`, `β ≥ 0`. -/
def polyFin (n : ℤ) : Finset (Fin (N + 1) → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc 0 n).filter fun α => ∑ i, α i = n

lemma mem_polyFin {n : ℤ} {α : Fin (N + 1) → ℤ} :
    α ∈ polyFin N n ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = n := by
  simp only [polyFin, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨fun i => (h i).1, hs⟩
  · rintro ⟨h, hs⟩
    refine ⟨fun i => ⟨h i, ?_⟩, hs⟩
    rw [← hs]
    exact single_le_sum (fun j _ => h j) (mem_univ i)

variable (N) in
/-- The exponents of the degree-`n` monomials `X^α` with all `α_i < 0`. -/
def negFin (n : ℤ) : Finset (Fin (N + 1) → ℤ) := (polyFin N (-n - N - 1)).image reflect

lemma mem_negFin {n : ℤ} {α : Fin (N + 1) → ℤ} :
    α ∈ negFin N n ↔ (∀ i, α i < 0) ∧ ∑ i, α i = n := by
  simp only [negFin, mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [mem_polyFin] at hβ
    refine ⟨fun i => ?_, ?_⟩
    · have := hβ.1 i
      simp only [reflect]
      omega
    · rw [sum_reflect, hβ.2]
      ring
  · rintro ⟨h, hs⟩
    refine ⟨reflect α, ?_, reflect_reflect α⟩
    rw [mem_polyFin]
    refine ⟨fun i => ?_, ?_⟩
    · have := h i
      simp only [reflect]
      omega
    · rw [sum_reflect, hs]
      ring

/-- The reflection identifies the polynomial exponents of degree `m` with the negative exponents
of the complementary degree `n = -m - N - 1`. -/
def reflectEquiv {n m : ℤ} (h : n + m = -(N : ℤ) - 1) : polyFin N m ≃ negFin N n where
  toFun β := ⟨reflect β.1, by
    obtain ⟨h1, h2⟩ := mem_polyFin.1 β.2
    rw [mem_negFin]
    refine ⟨fun i => ?_, ?_⟩
    · have := h1 i
      simp only [reflect]
      omega
    · rw [sum_reflect, h2]
      omega⟩
  invFun α := ⟨reflect α.1, by
    obtain ⟨h1, h2⟩ := mem_negFin.1 α.2
    rw [mem_polyFin]
    refine ⟨fun i => ?_, ?_⟩
    · have := h1 i
      simp only [reflect]
      omega
    · rw [sum_reflect, h2]
      omega⟩
  left_inv β := Subtype.ext (reflect_reflect β.1)
  right_inv α := Subtype.ext (reflect_reflect α.1)

@[simp] lemma reflectEquiv_apply {n m : ℤ} (h : n + m = -(N : ℤ) - 1) (β : polyFin N m) :
    (reflectEquiv h β : Fin (N + 1) → ℤ) = reflect β.1 := rfl

/-! ### The harmonic subcomplex -/

variable (R N) in
/-- Degree `0` of the harmonic subcomplex: global sections of `O(n)`. -/
def H0sub (n : ℤ) : Submodule R (constSys (Fin (N + 1)) R).Cochain :=
  Submodule.span R (Set.range fun β : polyFin N n => constC (Finsupp.single β.1 (1 : R)))

variable (R N) in
/-- Degree `N` of the harmonic subcomplex: the all-negative top classes of `O(n)`. -/
def HNsub (n : ℤ) : Submodule R (constSys (Fin (N + 1)) R).Cochain :=
  Submodule.span R (Set.range fun α : negFin N n => topC (Finsupp.single α.1 (1 : R)))

lemma linearIndependent_single_subtype (s : Finset (Fin (N + 1) → ℤ)) :
    LinearIndependent R fun β : s => Finsupp.single β.1 (1 : R) :=
  (Finsupp.basisSingleOne (R := R) (ι := Fin (N + 1) → ℤ)).linearIndependent.comp
    Subtype.val Subtype.val_injective

lemma linearIndependent_H0 (n : ℤ) :
    LinearIndependent R fun β : polyFin N n => constC (Finsupp.single β.1 (1 : R)) := by
  have := (linearIndependent_single_subtype (R := R) (polyFin N n)).map' (constCLin R N)
    (LinearMap.ker_eq_bot.2 constC_injective)
  exact this

lemma linearIndependent_HN (n : ℤ) :
    LinearIndependent R fun α : negFin N n => topC (Finsupp.single α.1 (1 : R)) := by
  have := (linearIndependent_single_subtype (R := R) (negFin N n)).map' (topCLin R N)
    (LinearMap.ker_eq_bot.2 topC_injective)
  exact this

/-- A Laurent sum is the combination of its monomials. -/
lemma eq_sum_single (p : L (Fin (N + 1)) R) :
    p = ∑ a ∈ p.support, p a • Finsupp.single a (1 : R) := by
  conv_lhs => rw [← Finsupp.sum_single p]
  refine sum_congr rfl fun a _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

lemma constC_mem_H0sub {n : ℤ} {p : L (Fin (N + 1)) R} (hp : ∀ a ∈ p.support, a ∈ polyFin N n) :
    constC p ∈ H0sub R N n := by
  rw [← constCLin_apply, eq_sum_single p, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, hp a ha⟩, rfl⟩)

lemma topC_mem_HNsub {n : ℤ} {q : L (Fin (N + 1)) R} (hq : ∀ a ∈ q.support, a ∈ negFin N n) :
    topC q ∈ HNsub R N n := by
  rw [← topCLin_apply, eq_sum_single q, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, hq a ha⟩, rfl⟩)

lemma H0sub_le_ker (n : ℤ) : H0sub R N n ≤ LinearMap.ker (constSys (Fin (N + 1)) R).d :=
  Submodule.span_le.2 (by rintro _ ⟨β, rfl⟩; exact d_constC _)

lemma HNsub_le_ker (n : ℤ) : HNsub R N n ≤ LinearMap.ker (constSys (Fin (N + 1)) R).d :=
  Submodule.span_le.2 (by rintro _ ⟨α, rfl⟩; exact d_topC _)

lemma H0sub_le_laurentTerm (n : ℤ) : H0sub R N n ≤ laurentTerm R N n 0 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨β, rfl⟩
  obtain ⟨h1, h2⟩ := mem_polyFin.1 β.2
  refine ⟨fun I a ha => ?_, fun I hI => ?_⟩
  · simp only [constC] at ha
    split_ifs at ha with hI
    · have ha := mem_singleton.1 (Finsupp.support_single_subset ha)
      subst ha
      refine ⟨h2, fun i hi => ?_⟩
      exact absurd (mem_neg.1 hi) (not_lt.2 (h1 i))
    · simp at ha
  · simp only [constC]
    rw [if_neg (fun h => hI ⟨le_rfl, by rw [h]; rfl⟩)]

lemma HNsub_le_laurentTerm (n : ℤ) : HNsub R N n ≤ laurentTerm R N n N := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨α, rfl⟩
  obtain ⟨_, h2⟩ := mem_negFin.1 α.2
  refine ⟨fun I a ha => ?_, fun I hI => ?_⟩
  · simp only [topC] at ha
    split_ifs at ha with hI
    · have ha := mem_singleton.1 (Finsupp.support_single_subset ha)
      subst ha
      exact ⟨h2, by rw [hI]; exact subset_univ _⟩
    · simp at ha
  · simp only [topC]
    rw [if_neg (fun h => hI ⟨by positivity, by rw [h, card_univ, Fintype.card_fin]; push_cast; ring⟩)]

variable (R N) in
/-- The terms of the harmonic subcomplex. -/
def harmonicTerm (n k : ℤ) : Submodule R (constSys (Fin (N + 1)) R).Cochain :=
  if k = 0 then H0sub R N n else if k = (N : ℤ) then HNsub R N n else ⊥

lemma harmonicTerm_le_ker (n k : ℤ) :
    harmonicTerm R N n k ≤ LinearMap.ker (constSys (Fin (N + 1)) R).d := by
  unfold harmonicTerm
  split_ifs
  · exact H0sub_le_ker n
  · exact HNsub_le_ker n
  · exact bot_le

lemma harmonicTerm_le_laurentTerm (n k : ℤ) : harmonicTerm R N n k ≤ laurentTerm R N n k := by
  unfold harmonicTerm
  split_ifs with h0 hN
  · subst h0; exact H0sub_le_laurentTerm n
  · subst hN; exact HNsub_le_laurentTerm n
  · exact bot_le

variable (R N) in
/-- **The harmonic subcomplex** (zero differential). -/
def harmonicCx (n : ℤ) : GradedCx R (constSys (Fin (N + 1)) R).Cochain where
  X k := harmonicTerm R N n k
  D _ := (constSys (Fin (N + 1)) R).d
  D_mem k c hc := by
    rw [LinearMap.mem_ker.1 (harmonicTerm_le_ker n k hc)]
    exact zero_mem _
  D_D _ c _ := (constSys (Fin (N + 1)) R).d_d c

variable (R N) in
/-- The inclusion of the harmonic subcomplex. -/
def harmonicIncl (n : ℤ) : (harmonicCx R N n).complex ⟶ (laurentCx R N n).complex :=
  GradedCx.hom (harmonicCx R N n) (laurentCx R N n) (fun _ => LinearMap.id)
    (fun k _ hc => harmonicTerm_le_laurentTerm n k hc) (fun _ _ _ => rfl)

/-! ### The projection onto the harmonic subcomplex -/

variable (R N) in
/-- The all-negative part of a Laurent sum, as a linear map. -/
def negPartLin : L (Fin (N + 1)) R →ₗ[R] L (Fin (N + 1)) R where
  toFun := negPart
  map_add' p q := by
    ext a
    simp only [negPart_apply, Finsupp.add_apply]
    split_ifs <;> simp
  map_smul' r p := by
    ext a
    simp only [negPart_apply, Finsupp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

variable (R N) in
/-- Degree-`0` projection: the constant cochain of the global section `(h c)_∅`. -/
def proj0 : (constSys (Fin (N + 1)) R).Cochain →ₗ[R] (constSys (Fin (N + 1)) R).Cochain :=
  (constCLin R N).comp
    ((LinearMap.proj (R := R) (φ := (constSys (Fin (N + 1)) R).M) ∅).comp (homotopyLin R N))

variable (R N) in
/-- Degree-`N` projection: the all-negative part of the top component. -/
def projN : (constSys (Fin (N + 1)) R).Cochain →ₗ[R] (constSys (Fin (N + 1)) R).Cochain :=
  (topCLin R N).comp
    ((negPartLin R N).comp (LinearMap.proj (R := R) (φ := (constSys (Fin (N + 1)) R).M) univ))

@[simp] lemma proj0_apply (c : (constSys (Fin (N + 1)) R).Cochain) :
    proj0 R N c = constC (homotopy c ∅) := rfl

@[simp] lemma projN_apply (c : (constSys (Fin (N + 1)) R).Cochain) :
    projN R N c = topC (negPart (c univ)) := rfl

variable (R N) in
/-- The degree-wise projection. -/
def projFun (k : ℤ) : (constSys (Fin (N + 1)) R).Cochain →ₗ[R] (constSys (Fin (N + 1)) R).Cochain :=
  if k = 0 then proj0 R N else if k = (N : ℤ) then projN R N else 0

variable (R N) in
/-- The degree-wise homotopy (switched off in degrees `≤ 0`). -/
def hFun (k : ℤ) : (constSys (Fin (N + 1)) R).Cochain →ₗ[R] (constSys (Fin (N + 1)) R).Cochain :=
  if 1 ≤ k then homotopyLin R N else 0

lemma proj0_mem {n : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain} (hc : AdmC n c) :
    proj0 R N c ∈ H0sub R N n := by
  rw [proj0_apply]
  refine constC_mem_H0sub fun a ha => ?_
  obtain ⟨hs, hsub⟩ := homotopy_adm hc ∅ a ha
  refine mem_polyFin.2 ⟨fun i => ?_, hs⟩
  by_contra hlt
  exact notMem_empty i (hsub (mem_neg.2 (not_le.1 hlt)))

lemma projN_mem {n : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain} (hc : AdmC n c) :
    projN R N c ∈ HNsub R N n := by
  rw [projN_apply]
  refine topC_mem_HNsub fun a ha => ?_
  rw [Finsupp.mem_support_iff, negPart_apply] at ha
  split_ifs at ha with hneg
  · have hs := (hc univ a (Finsupp.mem_support_iff.2 ha)).1
    refine mem_negFin.2 ⟨fun i => ?_, hs⟩
    exact mem_neg.1 (hneg ▸ mem_univ i)
  · exact absurd rfl ha

lemma projFun_mem {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain}
    (hc : c ∈ laurentTerm R N n k) : projFun R N k c ∈ harmonicTerm R N n k := by
  unfold projFun harmonicTerm
  split_ifs
  · exact proj0_mem hc.1
  · exact projN_mem hc.1
  · exact zero_mem _

/-- The top component of a coboundary has no all-negative part. -/
lemma negPart_d_univ {n : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain} (hc : AdmC n c) :
    negPart ((constSys (Fin (N + 1)) R).d c univ) = 0 := by
  ext a
  rw [negPart_apply, Finsupp.zero_apply]
  split_ifs with hneg
  · rw [d_coeff]
    refine sum_eq_zero fun i _ => ?_
    rw [coeff_eq_zero_of_neg hc (fun h => notMem_erase i univ (by rw [h]; exact mem_univ i))
      ((neg_eq_univ_iff a).1 hneg), smul_zero]
  · rfl

lemma projFun_d {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain}
    (hc : c ∈ laurentTerm R N n k) :
    projFun R N (k + 1) ((constSys (Fin (N + 1)) R).d c) =
      (constSys (Fin (N + 1)) R).d (projFun R N k c) := by
  rw [LinearMap.mem_ker.1 (harmonicTerm_le_ker n k (projFun_mem hc))]
  unfold projFun
  split_ifs with h0 hN'
  · rw [eq_zero_of_mem_laurentTerm_neg hc (by omega), map_zero, map_zero]
  · rw [projN_apply, negPart_d_univ hc.1]
    exact (topCLin R N).map_zero
  · rfl

lemma hFun_mem {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain}
    (hc : c ∈ laurentTerm R N n k) : hFun R N k c ∈ laurentTerm R N n (k - 1) := by
  unfold hFun
  split_ifs with hk
  · refine ⟨homotopy_adm hc.1, fun I hI => ?_⟩
    have hconc : (constSys (Fin (N + 1)) R).Conc (k.toNat + 1) c := fun I hI' =>
      hc.2 I fun h => hI' (by omega)
    exact homotopy_conc hconc I (fun h => hI ⟨by omega, by omega⟩)
  · exact zero_mem _

/-- **The retraction identity** `c = h (d c) + d (h c) + π c` on every Laurent term. -/
theorem retraction_identity (hN : 0 < N) {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain}
    (hc : c ∈ laurentTerm R N n k) :
    c = hFun R N (k + 1) ((constSys (Fin (N + 1)) R).d c) +
      (constSys (Fin (N + 1)) R).d (hFun R N k c) + projFun R N k c := by
  by_cases hk0 : k < 0
  · rw [eq_zero_of_mem_laurentTerm_neg hc hk0]
    simp
  by_cases hkN : (N : ℤ) < k
  · rw [eq_zero_of_mem_laurentTerm_gt hc hkN]
    simp
  push_neg at hk0 hkN
  have hcard : ∀ I : Finset (Fin (N + 1)), (I.card : ℤ) ≠ k + 1 → c I = 0 :=
    fun I hI => hc.2 I fun h => hI h.2
  have hcuniv : k ≠ N → c univ = 0 := fun h => hcard univ (by
    rw [card_univ, Fintype.card_fin]; push_cast; omega)
  funext J
  ext a
  simp only [Pi.add_apply, Finsupp.add_apply]
  rcases eq_or_lt_of_le hk0 with h0 | h0
  · -- degree zero
    subst h0
    have hh1 : hFun R N (0 + 1) = homotopyLin R N := if_pos (by omega)
    have hh0 : hFun R N 0 = 0 := if_neg (by omega)
    have hp : projFun R N 0 = proj0 R N := if_pos rfl
    rw [hh1, hh0, hp, LinearMap.zero_apply, map_zero, homotopyLin_apply, proj0_apply]
    have hconc : (constSys (Fin (N + 1)) R).Conc (0 + 1) c := fun I hI =>
      hcard I (by omega)
    have hb : ∀ I : Finset (Fin (N + 1)), I ≠ ∅ → homotopy c I = 0 := fun I hI =>
      homotopy_conc hconc I (fun h => hI (card_eq_zero.1 h))
    by_cases ha : (pos a).Nonempty
    · have key := d_homotopy_add c J a ha
      rw [d_of_conc_empty hb] at key
      simp only [Pi.zero_apply, Finsupp.zero_apply]
      rw [← key]
      ring
    · have hJ : c J a = 0 := by
        by_cases hJu : J = univ
        · subst hJu
          rw [hcuniv (by omega)]
          rfl
        · exact coeff_eq_zero_of_neg hc.1 hJu ha
      simp only [Pi.zero_apply, Finsupp.zero_apply, homotopy_coeff_of_neg _ _ a ha, hJ]
      simp only [constC]
      split_ifs
      · rw [homotopy_coeff_of_neg _ _ a ha]
        ring
      · simp
  · -- positive degree
    have hh1 : hFun R N (k + 1) = homotopyLin R N := if_pos (by omega)
    have hh0 : hFun R N k = homotopyLin R N := if_pos (by omega)
    rw [hh1, hh0, homotopyLin_apply, homotopyLin_apply]
    by_cases hkN' : k = N
    · have hp : projFun R N k = projN R N := by
        unfold projFun; rw [if_neg (by omega), if_pos hkN']
      rw [hp, projN_apply]
      have hdc : (constSys (Fin (N + 1)) R).d c = 0 :=
        eq_zero_of_mem_laurentTerm_gt (laurentTerm_d hc) (by omega)
      by_cases ha : (pos a).Nonempty
      · have key := d_homotopy_add c J a ha
        have hneg : negPart (c univ) a = 0 := by
          rw [negPart_apply, if_neg (fun h => ((neg_eq_univ_iff a).1 h) ha)]
        have htop : topC (negPart (c univ)) J a = 0 := by
          simp only [topC]
          split_ifs
          · exact hneg
          · rfl
        rw [htop, ← key]
        ring
      · rw [homotopy_coeff_of_neg _ _ a ha, d_homotopy_coeff_of_neg c J a ha]
        simp only [topC]
        split_ifs with hJ
        · subst hJ
          rw [negPart_apply, if_pos ((neg_eq_univ_iff a).2 ha)]
          ring
        · rw [coeff_eq_zero_of_neg hc.1 hJ ha]
          simp
    · have hp : projFun R N k = 0 := by
        unfold projFun; rw [if_neg (by omega), if_neg hkN']
      rw [hp, LinearMap.zero_apply]
      by_cases ha : (pos a).Nonempty
      · have key := d_homotopy_add c J a ha
        simp only [Pi.zero_apply, Finsupp.zero_apply]
        rw [← key]
        ring
      · rw [homotopy_coeff_of_neg _ _ a ha, d_homotopy_coeff_of_neg c J a ha]
        have hJ : c J a = 0 := by
          by_cases hJu : J = univ
          · subst hJu
            rw [hcuniv hkN']
            rfl
          · exact coeff_eq_zero_of_neg hc.1 hJu ha
        rw [hJ]
        simp

variable (R N) in
/-- The projection onto the harmonic subcomplex, as an actual chain map. -/
def harmonicProj (n : ℤ) : (laurentCx R N n).complex ⟶ (harmonicCx R N n).complex :=
  GradedCx.hom (laurentCx R N n) (harmonicCx R N n) (projFun R N)
    (fun _ _ hc => projFun_mem hc) (fun _ _ hc => projFun_d hc)

/-- On a global-section cochain the degree-`0` projection is the identity. -/
lemma homotopy_constC_empty {p : L (Fin (N + 1)) R}
    (hp : ∀ a ∈ p.support, (pos a).Nonempty) : homotopy (constC p) ∅ = p := by
  ext a
  rw [homotopy_apply, hCoeff]
  split_ifs with ha
  · simp only [System.cone, notMem_empty, if_false, sgn_empty, one_smul]
    change constC p {(pos a).min' ha} a = p a
    rw [constC_singleton]
  · by_contra hne
    exact ha (hp a (Finsupp.mem_support_iff.2 (Ne.symm hne)))

lemma projFun_harmonic {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain}
    (hc : c ∈ harmonicTerm R N n k) : projFun R N k c = c := by
  unfold projFun
  unfold harmonicTerm at hc
  split_ifs at hc ⊢ with h0 hN'
  · refine (LinearMap.eqOn_span' (f := proj0 R N) (g := LinearMap.id) ?_) hc
    rintro _ ⟨β, rfl⟩
    beta_reduce
    rw [proj0_apply, LinearMap.id_apply, homotopy_constC_empty]
    intro a ha
    have ha := mem_singleton.1 (Finsupp.support_single_subset ha)
    subst ha
    exact ⟨0, (mem_filter.2 ⟨mem_univ _, (mem_polyFin.1 β.2).1 0⟩)⟩
  · refine (LinearMap.eqOn_span' (f := projN R N) (g := LinearMap.id) ?_) hc
    rintro _ ⟨α, rfl⟩
    beta_reduce
    rw [projN_apply, LinearMap.id_apply, topC_univ]
    congr 1
    ext a
    rw [negPart_apply]
    split_ifs with hneg
    · rfl
    · rw [Finsupp.single_apply, if_neg]
      rintro rfl
      apply hneg
      rw [eq_univ_iff_forall]
      exact fun i => mem_neg.2 ((mem_negFin.1 α.2).1 i)
  · rw [Submodule.mem_bot] at hc
    rw [hc, map_zero]

variable (R N) in
/-- **The Laurent Čech complex is homotopy equivalent to its harmonic subcomplex.** -/
def laurentRetraction (hN : 0 < N) (n : ℤ) :
    HomotopyEquiv (laurentCx R N n).complex (harmonicCx R N n).complex where
  hom := harmonicProj R N n
  inv := harmonicIncl R N n
  homotopyHomInvId :=
    (GradedCx.homotopy (laurentCx R N n) (L := laurentCx R N n)
      (φ := 𝟙 _) (ψ := harmonicProj R N n ≫ harmonicIncl R N n) (hFun R N)
      (fun _ _ hc => hFun_mem hc)
      (fun _ x => retraction_identity hN x.2)).symm
  homotopyInvHomId := Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (projFun_harmonic x.2)))

end ArithCoh.PNSerre
