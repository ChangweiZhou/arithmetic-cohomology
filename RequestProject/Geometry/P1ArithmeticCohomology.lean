module

public import RequestProject.Geometry.P1AbsoluteDuality
public import RequestProject.Arith.CodifferentDuality

/-!
# Compact arithmetic cohomology of `O(n)` on `ℙ¹_R` and the geometric `i ↔ 2-i` duality
(G8–G11)

Let `R` be a commutative ring which is finite free over `ℤ` (e.g. `𝓞_K`; the Round-1 core needs
the terms of the two-term complex to be finitely generated free abelian groups).

**Instantiation.**  The finite free representative of the standard `ℙ¹` Čech complex of `O(n)` is
`P_n = [R^{(n+1)₊} --0--> R^{(-n-1)₊}]` (`P1Cohomology.lean`; its cohomology *is* the Čech
cohomology via `h0Equiv`, `h1Equiv`).  We feed `P_n` into the Round-1 compact cone:

  `H^i_cmp(ℙ¹_R, O(n)) := H^i_cmp(P_n) = H^i(Cone(P_n → P_{n,ℝ})[-1])`

(`p1H0cmp`, `p1H1cmp`, `p1H2cmp`) — no new cone is built.

**Computation from the definitions (G8–G10), valid for every `n`:**
* `p1H0cmp_eq_bot`: `H⁰_cmp = 0`;
* `p1H1cmp_equiv`: `H¹_cmp ≃ H⁰(O(n))_ℝ / H⁰(O(n))` (the Round-1 torus of Čech `H⁰`);
* `p1H2cmp_equiv`: `H²_cmp ≃ H¹(O(n))_ℝ / H¹(O(n))`.
Hence for `n ≥ 0`: `H¹_cmp ≃ (R^{n+1})_ℝ/R^{n+1}`, `H² = 0` (G8); for `n = -1` everything vanishes
(G9); for `n ≤ -2`: `H¹_cmp = 0` and `H²_cmp ≃ (R^{-n-1})_ℝ/R^{-n-1}` (G10) — `H¹` of `ℙ¹` is free, so
there is no torsion contribution in degree `1`.

**The principal endpoint (G11)** `p1Cech_compact_duality`:

  `ContChar(H^i_cmp(ℙ¹_R, O(n))) ≃ H^{2-i}_Čech(ℙ¹_R, O(-n-2) ⊗ Dinv)`,   `i = 0, 1, 2`,

obtained by composing the Round-1 `compactCone_pontryagin_duality_h*` for `P_n` with the explicit
residue duality G6 (coefficients `Dinv`).  The explicit formula
`p1Cech_compact_duality_h1_symm_mk` shows that the character attached to a Čech class
`[η] ∈ H¹(O(-n-2) ⊗ Dinv)` is `[(q, x)] ↦ (c ↦ Res(ι⁰(c) · η dx)(1))_ℝ(x) mod ℤ`: the pairing is the
residue pairing of `P1Residue.lean`, transported through AC1; likewise in degree 2
(`p1Cech_compact_duality_h2_symm_mk`) with the complementary residue pairing.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh.P1Cech

open ArithCoh.P1

/-! ### Functoriality of the torus `M_ℝ / M` -/

section Torus

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A group isomorphism `A ≃ B` induces `A_ℝ / A ≃ B_ℝ / B`. -/
def torusCongr (e : A ≃ₗ[ℤ] B) : Torus A ≃ₗ[ℤ] Torus B :=
  Submodule.Quotient.equiv _ _ ((LinearEquiv.baseChange ℤ ℝ A B e).restrictScalars ℤ) (by
    rw [← LinearMap.range_comp]
    have : ((LinearEquiv.baseChange ℤ ℝ A B e).restrictScalars ℤ).toLinearMap ∘ₗ realify A =
        realify B ∘ₗ e.toLinearMap := by
      ext a; rfl
    rw [this, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)])

lemma torus_subsingleton [Subsingleton A] : Subsingleton (Torus A) := by
  unfold Torus
  infer_instance

end Torus

variable (R : Type*) [CommRing R]

/-! ### Instantiation of the Round-1 compact cone -/

/-- The differential of `P_n` as a map of abelian groups (input of the Round-1 cone). -/
abbrev p1D (n : ℤ) : Pn0 R n →ₗ[ℤ] Pn1 R n := (PnD R R n).restrictScalars ℤ

/-- `H⁰_cmp(ℙ¹_R, O(n)) := H⁰_cmp(P_n)`. -/
abbrev p1H0cmp (n : ℤ) := H0cmp (p1D R n)

/-- `H¹_cmp(ℙ¹_R, O(n)) := H¹_cmp(P_n)`. -/
abbrev p1H1cmp (n : ℤ) := H1cmp (p1D R n)

/-- `H²_cmp(ℙ¹_R, O(n)) := H²_cmp(P_n)`. -/
abbrev p1H2cmp (n : ℤ) := H2cmp (p1D R n)

lemma p1D_eq_zero (n : ℤ) : p1D R n = 0 := rfl

lemma kerD_p1D (n : ℤ) : kerD (p1D R n) = ⊤ := by
  rw [p1D_eq_zero]; exact LinearMap.ker_zero

variable [Module.Free ℤ R]

/-! ### G8–G10 -/

/-- `H⁰_cmp(ℙ¹_R, O(n)) = 0` (Round-1 AC5). -/
theorem p1H0cmp_eq_bot (n : ℤ) : p1H0cmp R n = ⊥ := compactCone_h0 _

lemma torCoker_p1D_subsingleton (n : ℤ) : Subsingleton (torCoker (p1D R n)) := by
  rw [Submodule.subsingleton_iff_eq_bot]
  rw [eq_bot_iff]
  intro t ht
  induction t using Submodule.Quotient.induction_on with
  | _ q =>
  obtain ⟨k, hk, hkq⟩ := (mem_torsion_int_iff _).1 ht
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkq
  obtain ⟨p, hp⟩ := hkq
  rw [p1D_eq_zero, LinearMap.zero_apply] at hp
  have : q = 0 := (smul_eq_zero.1 hp.symm).resolve_left hk
  rw [this, Submodule.Quotient.mk_zero]
  exact Submodule.zero_mem _

/-- `H¹_cmp(P_n) ≃ (P_n⁰)_ℝ / P_n⁰` (Round-1 AC6 with vanishing torsion). -/
def p1H1cmp_equiv_torus (n : ℤ) : p1H1cmp R n ≃ₗ[ℤ] Torus (Pn0 R n) :=
  (LinearEquiv.ofBijective (h1Incl (p1D R n)) (by
      obtain ⟨hinj, hex, -⟩ := compactCone_h1_exact (p1D R n)
      refine ⟨hinj, fun w => ?_⟩
      have := torCoker_p1D_subsingleton R n
      exact (hex w).1 (Subsingleton.elim _ _))).symm.trans
    (torusCongr (LinearEquiv.ofTop _ (kerD_p1D R n)))

/-- **(G8–G10), degree 1.**  `H¹_cmp(ℙ¹_R, O(n)) ≃ H⁰_Čech(O(n))_ℝ / H⁰_Čech(O(n))`. -/
def p1H1cmp_equiv (n : ℤ) : p1H1cmp R n ≃ₗ[ℤ] Torus (H0 R R n) :=
  (p1H1cmp_equiv_torus R n).trans (torusCongr ((h0Equiv R R n).symm.restrictScalars ℤ))

lemma torCoker_p1D_eq_bot (n : ℤ) : torCoker (p1D R n) = ⊥ := by
  have := torCoker_p1D_subsingleton R n
  exact Submodule.eq_bot_of_subsingleton

/-- `F = coker(0) / torsion ≃ P_n¹`. -/
def freeCoker_p1D_equiv (n : ℤ) : FreeCoker (p1D R n) ≃ₗ[ℤ] Pn1 R n :=
  (Submodule.quotEquivOfEqBot _ (torCoker_p1D_eq_bot R n)).trans
    (Submodule.quotEquivOfEqBot _ (by rw [p1D_eq_zero]; exact LinearMap.range_zero))

/-- **(G8–G10), degree 2.**  `H²_cmp(ℙ¹_R, O(n)) ≃ H¹_Čech(O(n))_ℝ / H¹_Čech(O(n))`
(Round-1 AC7). -/
def p1H2cmp_equiv (n : ℤ) : p1H2cmp R n ≃ₗ[ℤ] Torus (H1 R R n) :=
  (compactCone_h2 (p1D R n)).trans (torusCongr ((freeCoker_p1D_equiv R n).trans
    ((h1Equiv R R n).symm.restrictScalars ℤ)))

lemma p1H1cmp_subsingleton {n : ℤ} (hn : n ≤ -1) : Subsingleton (p1H1cmp R n) := by
  have : Subsingleton (H0 R R n) := by
    rw [H0_eq_bot R R hn]; infer_instance
  have := torus_subsingleton (A := H0 R R n)
  exact (p1H1cmp_equiv R n).toEquiv.subsingleton

lemma p1H2cmp_subsingleton {n : ℤ} (hn : -1 ≤ n) : Subsingleton (p1H2cmp R n) := by
  have := H1_subsingleton R R (n := n) hn
  have := torus_subsingleton (A := H1 R R n)
  exact (p1H2cmp_equiv R n).toEquiv.subsingleton

/-- **(G8)** For `n ≥ 0`: `H⁰_cmp = 0`, `H¹_cmp ≃ (R^{n+1})_ℝ / R^{n+1}`, `H²_cmp = 0`. -/
theorem p1_compact_nonneg {n : ℤ} (hn : 0 ≤ n) :
    p1H0cmp R n = ⊥ ∧ Nonempty (p1H1cmp R n ≃ₗ[ℤ] Torus (Fin (n.toNat + 1) → R)) ∧
      Subsingleton (p1H2cmp R n) := by
  have h : h0rank n = n.toNat + 1 := by unfold h0rank; omega
  refine ⟨p1H0cmp_eq_bot R n, ⟨(p1H1cmp_equiv_torus R n).trans
    (torusCongr ((LinearEquiv.funCongrLeft R R (finCongr h.symm)).restrictScalars ℤ))⟩, ?_⟩
  exact p1H2cmp_subsingleton R (by omega)

/-- **(G9)** For `n = -1` all compact cohomology groups vanish. -/
theorem p1_compact_neg_one :
    p1H0cmp R (-1) = ⊥ ∧ Subsingleton (p1H1cmp R (-1)) ∧ Subsingleton (p1H2cmp R (-1)) :=
  ⟨p1H0cmp_eq_bot R _, p1H1cmp_subsingleton R le_rfl, p1H2cmp_subsingleton R le_rfl⟩

/-- **(G10)** For `n ≤ -2`: `H⁰_cmp = 0`, `H¹_cmp = 0`, `H²_cmp ≃ (R^{-n-1})_ℝ / R^{-n-1}`. -/
theorem p1_compact_le_neg_two {n : ℤ} (hn : n ≤ -2) :
    p1H0cmp R n = ⊥ ∧ Subsingleton (p1H1cmp R n) ∧
      Nonempty (p1H2cmp R n ≃ₗ[ℤ] Torus (Fin (-n - 1).toNat → R)) :=
  ⟨p1H0cmp_eq_bot R n, p1H1cmp_subsingleton R (by omega), ⟨(compactCone_h2 (p1D R n)).trans
    (torusCongr (freeCoker_p1D_equiv R n))⟩⟩

/-! ### G11: the geometric `i ↔ 2-i` duality on `ℙ¹_R` -/

/-- `H⁰` of the reversed complex `RHom(P_n, Dinv)[1]` is `Hom_R(P_n¹, Dinv)` (the differential is
zero), and by G6-complementary this is `H⁰_Čech(O(-n-2) ⊗ Dinv)`. -/
def revH0_p1_equiv (n : ℤ) : RevH0 R (PnD R R n) ≃ₗ[R] H0 R (Dinv ℤ R) (-n - 2) :=
  (LinearEquiv.ofTop _ (LinearMap.ker_eq_top.2 (by
    ext r : 1; simp only [revD_apply, PnD, LinearMap.comp_zero, neg_zero, LinearMap.zero_apply]))).trans
    ((LinearEquiv.arrowCongr (h1Equiv R R n).symm (LinearEquiv.refl R (Dinv ℤ R))).trans
      (serreDualityH0 R (Dinv ℤ R) n).symm)

/-- `H¹` of the reversed complex is `Hom_R(P_n⁰, Dinv)`, and by G6 this is
`H¹_Čech(O(-n-2) ⊗ Dinv)`. -/
def revH1_p1_equiv (n : ℤ) : RevH1 R (PnD R R n) ≃ₗ[R] H1 R (Dinv ℤ R) (-n - 2) :=
  (Submodule.quotEquivOfEqBot _ (LinearMap.range_eq_bot.2 (by
    ext r : 1; simp only [revD_apply, PnD, LinearMap.comp_zero, neg_zero, LinearMap.zero_apply]))).trans
    ((LinearEquiv.arrowCongr (h0Equiv R R n).symm (LinearEquiv.refl R (Dinv ℤ R))).trans
      (serreDualityH1 R (Dinv ℤ R) n).symm)

variable [Module.Finite ℤ R] [TopologicalSpace R]

/-- **G11, degree 2.**  `ContChar(H²_cmp(ℙ¹_R, O(n))) ≃ H⁰_Čech(ℙ¹_R, O(-n-2) ⊗ Dinv)`. -/
def p1Cech_compact_duality_h2 (n : ℤ) :
    ContChar (p1H2cmp R n) ≃+ H0 R (Dinv ℤ R) (-n - 2) :=
  (compactCone_pontryagin_duality_h2 R (PnD R R n)).trans (revH0_p1_equiv R n).toAddEquiv

/-- **G11, degree 1.**  `ContChar(H¹_cmp(ℙ¹_R, O(n))) ≃ H¹_Čech(ℙ¹_R, O(-n-2) ⊗ Dinv)`. -/
def p1Cech_compact_duality_h1 (n : ℤ) :
    ContChar (p1H1cmp R n) ≃+ H1 R (Dinv ℤ R) (-n - 2) :=
  (compactCone_pontryagin_duality_h1 R (PnD R R n)).trans (revH1_p1_equiv R n).toAddEquiv

/-- **G11, degree 0.**  `ContChar(H⁰_cmp(ℙ¹_R, O(n))) ≃ H²_Čech(ℙ¹_R, O(-n-2) ⊗ Dinv) = 0`. -/
def p1Cech_compact_duality_h0 (n : ℤ) : ContChar (p1H0cmp R n) ≃+ H2 :=
  compactCone_pontryagin_duality_h0 R (PnD R R n)

/-- **(G11) Geometric degree-reversing arithmetic duality on `ℙ¹_R` (standard Čech model).**
For a commutative ring `R` finite free over `ℤ` (e.g. `𝓞_K`), `Dinv = Hom_ℤ(R, ℤ)`, and every
integer `n`:

  `ContChar(H^i_cmp(ℙ¹_R, O(n))) ≃ H^{2-i}_Čech(ℙ¹_R, O(-n-2) ⊗ Dinv)`   for `i = 0, 1, 2`,

where `H^i_cmp(ℙ¹_R, O(n))` is the Round-1 compact cone of the finite free representative `P_n` of
the standard two-chart Čech complex of `O(n)`, and `H^j_Čech` is the cohomology of the standard
two-chart Čech complex.  The isomorphisms are induced by the Round-1 chain-level character pairing
composed with the explicit residue pairing (`p1Cech_compact_duality_h1_symm_mk`). -/
theorem p1Cech_compact_duality (n : ℤ) :
    Nonempty (ContChar (p1H0cmp R n) ≃+ H2) ∧
    Nonempty (ContChar (p1H1cmp R n) ≃+ H1 R (Dinv ℤ R) (-n - 2)) ∧
    Nonempty (ContChar (p1H2cmp R n) ≃+ H0 R (Dinv ℤ R) (-n - 2)) :=
  ⟨⟨p1Cech_compact_duality_h0 R n⟩, ⟨p1Cech_compact_duality_h1 R n⟩,
    ⟨p1Cech_compact_duality_h2 R n⟩⟩

/-- **The pairing underlying G11 (degree 1) is the residue pairing.**  The character of
`H¹_cmp(ℙ¹_R, O(n))` attached to a Čech class `[η] ∈ H¹(O(-n-2) ⊗ Dinv)` sends the class of a
cocycle `(q, x)` (`x ∈ (P_n⁰)_ℝ`) to `φ_ℝ(x) mod ℤ`, where `φ : P_n⁰ → ℤ` is
`c ↦ Res_{x=0}(ι⁰(c) · η dx)(1)` — the residue pairing of the global section `ι⁰(c)` of `O(n)` with
`η`, evaluated through AC1. -/
theorem p1Cech_compact_duality_h1_symm_mk (n : ℤ) (η : C1 (Dinv ℤ R))
    (z : Z1cmp (p1D R n)) :
    (p1Cech_compact_duality_h1 R n).symm (Submodule.Quotient.mk η) (Submodule.Quotient.mk z) =
      ((realExt (codifferentDualEquiv (S := ℤ)
          ((resPairC R (Dinv ℤ R)).flip η ∘ₗ LinearMap.fst R _ _ ∘ₗ h0SectionC R R n)) z.1.2 : ℝ) :
        AddCircle (1 : ℝ)) := by
  set s : CodifferentDual ℤ R (Pn0 R n) :=
    (resPairC R (Dinv ℤ R)).flip η ∘ₗ LinearMap.fst R _ _ ∘ₗ h0SectionC R R n with hs
  have key : (revH1_p1_equiv R n).symm (Submodule.Quotient.mk η) = Submodule.Quotient.mk s := by
    rw [LinearEquiv.symm_apply_eq]
    simp only [revH1_p1_equiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEqBot_apply_mk]
    rw [eq_comm, LinearEquiv.symm_apply_eq]
    ext t
    rw [serreDualityH1_apply, serrePairing_mk, LinearEquiv.arrowCongr_apply]
    simp only [LinearEquiv.symm_symm, LinearEquiv.refl_apply, hs, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.fst_apply, LinearMap.flip_apply]
    have h := congrArg Subtype.val ((h0Equiv R R n).symm_apply_apply t)
    rw [h0Equiv_symm_apply] at h
    have h' : h0SectionC R R n (h0Equiv R R n t) = (t : C0 R) := h
    rw [h']
  change (compactCone_pontryagin_duality_h1 R (PnD R R n)).symm
      ((revH1_p1_equiv R n).symm (Submodule.Quotient.mk η)) (Submodule.Quotient.mk z) = _
  rw [key, compactCone_pontryagin_duality_h1_symm_apply]

omit [Module.Free ℤ R] [Module.Finite ℤ R] [TopologicalSpace R] in
/-- **The pairing underlying G11 (degree 2) is the residue pairing.**  The character of
`H²_cmp(ℙ¹_R, O(n))` attached to a global section `s ∈ H⁰(O(-n-2) ⊗ Dinv)` sends `[y]`
(`y ∈ (P_n¹)_ℝ`) to `φ_ℝ(y) mod ℤ`, where `φ : P_n¹ → ℤ` is `c ↦ Res(s · ι¹(c) dx)(1)`: the
complementary residue pairing of `s` with the Čech class `[ι¹(c)] ∈ H¹(O(n))`. -/
theorem p1Cech_compact_duality_h2_symm_mk (n : ℤ) (s : H0 R (Dinv ℤ R) (-n - 2))
    (y : TensorProduct ℤ ℝ (Pn1 R n)) :
    (p1Cech_compact_duality_h2 R n).symm s (Submodule.Quotient.mk y) =
      ((realExt (codifferentDualEquiv (S := ℤ)
          (serrePairing' R (Dinv ℤ R) n s ∘ₗ (LinearMap.range (cechD R R n)).mkQ ∘ₗ
            h1LiftC R R n)) y : ℝ) : AddCircle (1 : ℝ)) := by
  set r : CodifferentDual ℤ R (Pn1 R n) :=
    serrePairing' R (Dinv ℤ R) n s ∘ₗ (LinearMap.range (cechD R R n)).mkQ ∘ₗ h1LiftC R R n
    with hr
  have hmem : r ∈ RevH0 R (PnD R R n) := by
    rw [LinearMap.mem_ker]
    ext c : 1
    simp only [revD_apply, PnD, LinearMap.comp_zero, neg_zero]
  have key : (revH0_p1_equiv R n).symm s = ⟨r, hmem⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    simp only [revH0_p1_equiv, LinearEquiv.trans_apply]
    rw [eq_comm, LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun η => ?_
    rw [serreDualityH0_apply, LinearEquiv.arrowCongr_apply]
    simp only [LinearEquiv.symm_symm, LinearEquiv.refl_apply, LinearEquiv.ofTop_apply, hr,
      LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    rw [← h1Equiv_symm_apply, LinearEquiv.symm_apply_apply]
  change (compactCone_pontryagin_duality_h2 R (PnD R R n)).symm
      ((revH0_p1_equiv R n).symm s) (Submodule.Quotient.mk y) = _
  rw [key, compactCone_pontryagin_duality_h2_symm_apply]

end ArithCoh.P1Cech
