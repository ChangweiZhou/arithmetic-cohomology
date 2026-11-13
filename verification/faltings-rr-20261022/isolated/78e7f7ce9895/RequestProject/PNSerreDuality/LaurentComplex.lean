module

public import RequestProject.PNSerreDuality.GradedComplex
public import RequestProject.PNSerreDuality.LaurentTracePairingContinuation

/-!
# The Laurent Čech complexes as integer-graded cochain complexes, and the trace chain map

For `ι = Fin (N + 1)` and a degree `n`, the admissible Laurent cochains of degree `n` concentrated
in cardinality `k + 1` (and zero for `k < 0`) form the term of degree `k` of an actual
`CochainComplex (ModuleCat R) ℤ` (`laurentCx n`), with the unchanged Čech differential of the
constant system.

The prefix–suffix trace pairing gives an actual chain map

`laurentTraceMap a b : laurentCx b ⟶ dualCx (laurentCx a) N`,

`y ↦ (x ↦ laurentPairing (N - k) x y)` in degree `k`. Its commutation with the differentials is
exactly the differential identity `laurentPairing_d`, with the sign `(-1)^{N-k}` of the shifted
dual.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### Admissibility is a linear condition preserved by the differential -/

lemma adm_zero (n : ℤ) (I : Finset (Fin (N + 1))) : Adm n I (0 : L (Fin (N + 1)) R) := by
  intro a ha
  simp at ha

lemma adm_add {n : ℤ} {I : Finset (Fin (N + 1))} {p q : L (Fin (N + 1)) R}
    (hp : Adm n I p) (hq : Adm n I q) : Adm n I (p + q) := by
  intro a ha
  rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
  exacts [hp a h, hq a h]

lemma adm_smul {n : ℤ} {I : Finset (Fin (N + 1))} {p : L (Fin (N + 1)) R} (r : R)
    (hp : Adm n I p) : Adm n I (r • p) :=
  fun a ha => hp a (Finsupp.support_smul ha)

lemma admC_d {n : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain} (hc : AdmC n c) :
    AdmC n ((constSys (Fin (N + 1)) R).d c) := by
  intro J a ha
  rw [Finsupp.mem_support_iff, d_coeff] at ha
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hmem : a ∈ (c (J.erase i)).support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    rw [h0, smul_zero] at hne
    exact hne rfl
  obtain ⟨hs, hsub⟩ := hc _ a hmem
  exact ⟨hs, hsub.trans (erase_subset i J)⟩

/-! ### The Laurent Čech complex -/

variable (R N) in
/-- Admissible Laurent cochains of degree `n` in Čech degree `k`. -/
def laurentTerm (n k : ℤ) : Submodule R (constSys (Fin (N + 1)) R).Cochain where
  carrier := {c | AdmC n c ∧
    ∀ I : Finset (Fin (N + 1)), ¬ (0 ≤ k ∧ (I.card : ℤ) = k + 1) → c I = 0}
  zero_mem' := ⟨fun I => adm_zero n I, fun _ _ => rfl⟩
  add_mem' := fun {c c'} hc hc' => ⟨fun I => adm_add (hc.1 I) (hc'.1 I), fun I hI => by
    change c I + c' I = 0
    rw [hc.2 I hI, hc'.2 I hI, add_zero]⟩
  smul_mem' := fun r c hc => ⟨fun I => adm_smul r (hc.1 I), fun I hI => by
    change r • c I = 0
    rw [hc.2 I hI, smul_zero]⟩

lemma mem_laurentTerm {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain} :
    c ∈ laurentTerm R N n k ↔ AdmC n c ∧
      ∀ I : Finset (Fin (N + 1)), ¬ (0 ≤ k ∧ (I.card : ℤ) = k + 1) → c I = 0 := Iff.rfl

lemma laurentTerm_d {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain}
    (hc : c ∈ laurentTerm R N n k) :
    (constSys (Fin (N + 1)) R).d c ∈ laurentTerm R N n (k + 1) := by
  refine ⟨admC_d hc.1, fun J hJ => ?_⟩
  rw [System.d_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc.2 (J.erase i) ?_, map_zero, smul_zero]
  rintro ⟨hk, hcard⟩
  apply hJ
  rw [card_erase_of_mem hi] at hcard
  have := card_pos.2 ⟨i, hi⟩
  omega

/-- A Laurent cochain in negative degree vanishes. -/
lemma eq_zero_of_mem_laurentTerm_neg {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain}
    (hc : c ∈ laurentTerm R N n k) (hk : k < 0) : c = 0 := by
  funext I
  exact hc.2 I fun h => by omega

/-- A Laurent cochain above the top degree vanishes. -/
lemma eq_zero_of_mem_laurentTerm_gt {n k : ℤ} {c : (constSys (Fin (N + 1)) R).Cochain}
    (hc : c ∈ laurentTerm R N n k) (hk : (N : ℤ) < k) : c = 0 := by
  funext I
  refine hc.2 I fun h => ?_
  have := card_le_univ I
  rw [Fintype.card_fin] at this
  omega

variable (R N) in
/-- **The Laurent Čech complex of degree `n`**, as an actual integer-graded cochain complex. -/
def laurentCx (n : ℤ) : GradedCx R (constSys (Fin (N + 1)) R).Cochain where
  X k := laurentTerm R N n k
  D _ := (constSys (Fin (N + 1)) R).d
  D_mem _ _ hc := laurentTerm_d hc
  D_D _ c _ := (constSys (Fin (N + 1)) R).d_d c

/-! ### The trace chain map -/

variable (R N) in
/-- The prefix–suffix pairing as a bilinear map of Laurent cochains. -/
def laurentPairingBilin (p : ℕ) :
    (constSys (Fin (N + 1)) R).Cochain →ₗ[R] (constSys (Fin (N + 1)) R).Cochain →ₗ[R] R :=
  LinearMap.mk₂ R (laurentPairing p) (laurentPairing_add_left p)
    (fun r x y => by rw [laurentPairing_smul_left]; rfl) (laurentPairing_add_right p)
    (fun r x y => by rw [laurentPairing_smul_right]; rfl)

@[simp] lemma laurentPairingBilin_apply (p : ℕ) (x y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairingBilin R N p x y = laurentPairing p x y := rfl

/-- The chain identity in the form required by `GradedCx.toDualCx`. -/
theorem laurentPairing_chain (a b i : ℤ) (y x : (constSys (Fin (N + 1)) R).Cochain)
    (hy : y ∈ laurentTerm R N b i) (hx : x ∈ laurentTerm R N a (N - (i + 1))) :
    laurentPairing (N - (i + 1)).toNat x ((constSys (Fin (N + 1)) R).d y) =
      ((N - i : ℤ).negOnePow : ℤ) •
        laurentPairing (N - i).toNat ((constSys (Fin (N + 1)) R).d x) y := by
  by_cases hi : i < 0
  · rw [eq_zero_of_mem_laurentTerm_neg hy hi]
    simp [laurentPairing, laurentTrace]
  by_cases hiN : (N : ℤ) ≤ i
  · rw [eq_zero_of_mem_laurentTerm_neg hx (by omega)]
    simp [laurentPairing, laurentTrace]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = N - (i + 1) := ⟨(N - (i + 1)).toNat, by omega⟩
  have h1 : (N - (i + 1)).toNat = p := by omega
  have h2 : (N - i).toNat = p + 1 := by omega
  have h3 : N - i = ((p + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [h1, h2, h3, Int.coe_negOnePow_natCast, zsmul_eq_mul]
  have key := laurentPairing_d x y hx.1 hy.1 (p := p) (by omega)
  push_cast
  have hs : ((-1 : R) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination ((-1 : R) ^ p) * key -
    laurentPairing p x ((constSys (Fin (N + 1)) R).d y) * hs

variable (R N) in
/-- **The trace chain map** from the Laurent complex of degree `b` to the `N`-shifted linear dual
of the Laurent complex of degree `a`: in degree `k`, `y ↦ (x ↦ laurentPairing (N - k) x y)`. -/
def laurentTraceMap (a b : ℤ) :
    (laurentCx R N b).complex ⟶ dualCx (laurentCx R N a).complex N :=
  GradedCx.toDualCx (laurentCx R N b) (laurentCx R N a) N
    (fun k => (laurentPairingBilin R N (N - k).toNat).flip)
    (fun i y x hy hx => laurentPairing_chain a b i y x hy hx)

@[simp] lemma laurentTraceMap_apply (a b k : ℤ) (y : laurentTerm R N b k)
    (x : laurentTerm R N a (N - k)) :
    ((laurentTraceMap R N a b).f k).hom y x = laurentPairing (N - k).toNat x.1 y.1 := rfl

end ArithCoh.PNSerre
