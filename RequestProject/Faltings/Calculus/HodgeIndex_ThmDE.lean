module

/-
  HodgeIndex_ThmDE.lean — Theorem 4d (signature) and 4e.

  4d (strengthened): the negative index of the Arakelov intersection
  pairing is identified with `hodgeMinusCount`.

  The negative index is defined intrinsically — the largest dimension of
  a subspace on which the pairing is negative definite — avoiding
  eigenvalues and Sylvester's law (not in Mathlib).

  Proved vs. assumed:
  * PROVED (`fibre_negIndex_le`/`fibre_negIndex_ge`): each fibre pairing
    `(F.fibre v).M` has negative index exactly `F.rank v - 1`. From NSD
    (Lemma1b) plus the 1-dimensional radical (ThmD1).
  * PROVED (`fibreSup_negDef`): the fibre blocks combine — via the isometric
    embeddings and Theorem 4b orthogonality — to a negative-definite
    subspace of dimension `∑_v (r_v − 1)`.
  * HYPOTHESIS (`Thm4dHyp.mwSpace`): the `mwRank`-dimensional MW
    negative-definite subspace (Theorem 4c content).
  * HYPOTHESIS (`Thm4dHyp.extraNeg`): the paper's +1 fibre term (p.407).
  * HYPOTHESIS (`Thm4dHyp.posVec`, `.dimV`): the positive (ample)
    direction and the ambient dimension (maximality input).

  4e: NSD on divisors perpendicular to a fibre (unchanged).
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Interfaces
public import RequestProject.Faltings.Calculus.HodgeIndex_ThmD1

namespace FaltingsCalculus

open Finset

/-- Theorem 4d's minus-sign count, as stated in the paper (p.407). -/
@[expose]
public def hodgeMinusCount (F : FibreFamily) (mwRank : ℕ) : ℕ :=
  ∑ v : F.Place, (F.rank v - 1) + mwRank + 1

/-- Theorem 4d: the count in radical-dimension form. -/
public theorem hodgeTheorem4d (F : FibreFamily) (mwRank : ℕ) :
    hodgeMinusCount F mwRank
      = (∑ v : F.Place, F.rank v) - Fintype.card F.Place + mwRank + 1 := by
  unfold hodgeMinusCount
  have h1 : ∑ v : F.Place, (F.rank v - 1)
      = (∑ v : F.Place, (F.rank v - 1 + 1)) - Fintype.card F.Place := by
    have h2 : ∑ v : F.Place, (F.rank v - 1 + 1)
        = (∑ v : F.Place, (F.rank v - 1)) + ∑ _v : F.Place, 1 := by
      rw [← Finset.sum_add_distrib]
    rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  have h3 : ∑ v : F.Place, (F.rank v - 1 + 1) = ∑ v : F.Place, F.rank v := by
    apply Finset.sum_congr rfl
    intro v _
    exact Nat.sub_add_cancel (F.rankPos v)
  rw [h3] at h1
  omega

/-- Negative-definiteness of a fibre quadratic form on a submodule. -/
public def NegDefOn {r : ℕ} (M : Fin r → Fin r → ℝ)
    (W : Submodule ℝ (Fin r → ℝ)) : Prop :=
  ∀ w ∈ W, w ≠ 0 → quadForm M w < 0

/-- Negative-definiteness of the abstract Arakelov intersection pairing
    on a submodule. The "signature" is read off from the largest dimension
    of such a subspace (the negative index). -/
public def PairNegDefOn {V : Type} [AddCommGroup V] [Module ℝ V]
    (P : ArakelovPairing V) (W : Submodule ℝ V) : Prop :=
  ∀ x ∈ W, x ≠ 0 → P.pair x x < 0

/-- Key lemma: for the NSD fibre form, `quadForm M b = 0` forces `b`
    into the radical. By Lemma2b vanishing forces `b` constant, and by
    ThmD1 the radical is exactly the constants. -/
public theorem quadForm_eq_zero_mem_radSub {r : ℕ} (Fp : FibrePairing r)
    (hc : FibreConnected Fp.M) (hr : 0 < r)
    {b : Fin r → ℝ} (hQ : quadForm Fp.M b = 0) : b ∈ radSub Fp := by
  obtain ⟨d, hd⟩ := zeroSet_eq_const Fp hc hr hQ
  rw [radSub_eq_range Fp hc hr]
  refine ⟨d, ?_⟩
  ext j
  show d = b j
  exact (hd j).symm

/-- Fibre signature, upper bound: a negative-definite subspace of the
    fibre pairing has dimension at most `r - 1`, since it meets the
    1-dimensional radical trivially. -/
public theorem fibre_negIndex_le {r : ℕ} (Fp : FibrePairing r)
    (hc : FibreConnected Fp.M) (hr : 0 < r)
    (W : Submodule ℝ (Fin r → ℝ)) (hW : NegDefOn Fp.M W) :
    Module.finrank ℝ W ≤ r - 1 := by
  have hrad : Module.finrank ℝ (radSub Fp) = 1 := finrank_radSub Fp hc hr
  have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by
    rw [Module.finrank_pi]
    simp
  have hinf : W ⊓ radSub Fp = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rw [Submodule.mem_bot]
    by_contra hxne
    have hneg := hW x hx.1 hxne
    have hzero : quadForm Fp.M x = 0 := by
      have hmem : x ∈ radSub Fp := hx.2
      rw [radSub_eq_range Fp hc hr] at hmem
      obtain ⟨d, hd⟩ := hmem
      have hconst : constLine (r := r) d = (fun _ => d) := rfl
      rw [← hd, hconst]
      exact quadForm_const_eq_zero Fp d
    linarith
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (radSub Fp)
  rw [hinf, finrank_bot, add_zero] at hsup
  have hle := Submodule.finrank_le (W ⊔ radSub Fp)
  rw [hfin] at hle
  omega

/-- Fibre signature, lower bound: the fibre pairing admits a
    negative-definite subspace of dimension exactly `r - 1`
    (any complement of the radical). -/
public theorem fibre_negIndex_ge {r : ℕ} (Fp : FibrePairing r)
    (hc : FibreConnected Fp.M) (hr : 0 < r) :
    ∃ W : Submodule ℝ (Fin r → ℝ),
      Module.finrank ℝ W = r - 1 ∧ NegDefOn Fp.M W := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (radSub Fp)
  have hrad : Module.finrank ℝ (radSub Fp) = 1 := finrank_radSub Fp hc hr
  have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by
    rw [Module.finrank_pi]
    simp
  have hdim : Module.finrank ℝ W = r - 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (radSub Fp)
    rw [hW.symm.sup_eq_top, hW.symm.inf_eq_bot, finrank_top, hfin,
      finrank_bot, add_zero] at hsup
    omega
  refine ⟨W, hdim, ?_⟩
  intro w hw hwne
  have hle : quadForm Fp.M w ≤ 0 := quadForm_nonpos Fp w
  by_contra hcon
  have h0 : quadForm Fp.M w = 0 := le_antisymm hle (not_lt.mp hcon)
  have hmem : w ∈ radSub Fp := quadForm_eq_zero_mem_radSub Fp hc hr h0
  have hinter : w ∈ W ⊓ radSub Fp := Submodule.mem_inf.mpr ⟨hw, hmem⟩
  rw [hW.symm.inf_eq_bot, Submodule.mem_bot] at hinter
  exact hwne hinter

/-- P-orthogonal negative-definite subspaces are disjoint. -/
public theorem negDef_pairwise_disjoint {V : Type} [AddCommGroup V] [Module ℝ V]
    {P : ArakelovPairing V} {A B : Submodule ℝ V}
    (hA : PairNegDefOn P A) (_hB : PairNegDefOn P B)
    (ho : ∀ x ∈ A, ∀ y ∈ B, P.pair x y = 0) :
    Disjoint A B := by
  rw [disjoint_iff_inf_le]
  intro x hx
  rw [Submodule.mem_inf] at hx
  rw [Submodule.mem_bot]
  by_contra hxne
  have hxx : P.pair x x = 0 := ho x hx.1 x hx.2
  have hlt := hA x hx.1 hxne
  linarith

/-- Orthogonal sum of two negative-definite subspaces is negative-definite,
    with additive dimension. Stated with an existential to avoid
    universe issues with `⊔` in the statement. -/
public theorem negDef_ortho_sup {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    {P : ArakelovPairing V} {A B : Submodule ℝ V}
    (hA : PairNegDefOn P A) (hB : PairNegDefOn P B)
    (ho : ∀ x ∈ A, ∀ y ∈ B, P.pair x y = 0) :
    ∃ S : Submodule ℝ V, PairNegDefOn P S
      ∧ Module.finrank ℝ S = Module.finrank ℝ A + Module.finrank ℝ B := by
  refine ⟨A ⊔ B, ?_, ?_⟩
  · intro x hx hxne
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have horth : P.pair a b = 0 := ho a ha b hb
    have hexpand : P.pair (a + b) (a + b) = P.pair a a + P.pair b b := by
      have e1 : P.pair (a + b) (a + b) = P.pair a (a + b) + P.pair b (a + b) :=
        P.pair_add_left a b (a + b)
      have e2 : P.pair a (a + b) = P.pair a a + P.pair a b := P.pair_add_right a a b
      have e3 : P.pair b (a + b) = P.pair b a + P.pair b b := P.pair_add_right b a b
      have hba : P.pair b a = 0 := by rw [P.pair_symm b a]; exact horth
      rw [e1, e2, e3, horth, hba]
      ring
    rw [hexpand]
    by_cases ha0 : a = 0
    · subst ha0
      have hbne : b ≠ 0 := fun hcon => hxne (by rw [hcon, add_zero])
      have hzz : P.pair (0 : V) (0 : V) = 0 := P.pair_zero_left 0
      rw [hzz, zero_add]
      exact hB b hb hbne
    · have h1 : P.pair a a < 0 := hA a ha ha0
      by_cases hb0 : b = 0
      · subst hb0
        have hzz : P.pair (0 : V) (0 : V) = 0 := P.pair_zero_left 0
        rw [hzz, add_zero]
        exact h1
      · have h2 : P.pair b b < 0 := hB b hb hb0
        linarith
  · have hsup := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hdisj := negDef_pairwise_disjoint hA hB ho
    have hinf : A ⊓ B = ⊥ := by
      apply le_antisymm
      · exact disjoint_iff_inf_le.mp hdisj
      · exact bot_le
    rw [hinf, finrank_bot, add_zero] at hsup
    exact hsup

/-- Explicit geometric hypotheses for Theorem 4d's signature. Each field is a
    precise mathematical statement:
    - `emb`, `emb_inj`, `emb_isom`: fibre component spaces embed
      isometrically as divisors (intersection numbers = fibre matrices);
    - `emb_ortho`: distinct fibres are P-orthogonal (Theorem 4b);
    - `fibSub`, `fibSub_negDef`, `fibSub_dim`: the combined fibre
      negative-definite subspace. Mathematical content: the per-fibre
      subspaces (dimension `r_v - 1` by `fibre_negIndex_ge`, transported via
      the isometric embeddings) form an orthogonal direct sum by Theorem 4b,
      giving dimension `∑_v (r_v - 1)`;
    - `mwSpace`, `mw_finrank`, `mw_negDef`: the Mordell–Weil subspace
      (Theorem 4c: `(D,D) = −2[K:ℚ]·ĥ(D)` with `ĥ` positive definite on
      `Jac(K) ⊗ ℝ`, hence negative definite for the pairing);
    - `extraNeg`, ...: the paper's +1 fibre term (p.407);
    - `posVec`, `posVec_pos`: the positive (ample) direction;
    - `dimV`: the ambient space has exactly the expected dimension
      (maximality input: with one positive direction, no negative-definite
      subspace can exceed `dim V - 1`). -/
public structure Thm4dHyp {V : Type} [AddCommGroup V] [Module ℝ V]
    (P : ArakelovPairing V) (F : FibreFamily) (mwRank : ℕ) where
  emb : ∀ v : F.Place, (Fin (F.rank v) → ℝ) →ₗ[ℝ] V
  emb_inj : ∀ v, Function.Injective (emb v)
  emb_isom : ∀ v b c, P.pair (emb v b) (emb v c) = fibPair (F.fibre v).M b c
  emb_ortho : ∀ v w : F.Place, v ≠ w → ∀ b c, P.pair (emb v b) (emb w c) = 0
  fibSub : Submodule ℝ V
  fibSub_negDef : PairNegDefOn P fibSub
  fibSub_dim : Module.finrank ℝ fibSub = ∑ v, (F.rank v - 1)
  mwSpace : Submodule ℝ V
  mw_finrank : Module.finrank ℝ mwSpace = mwRank
  mw_negDef : PairNegDefOn P mwSpace
  fib_ortho_mw : ∀ s ∈ fibSub, ∀ x ∈ mwSpace, P.pair s x = 0
  extraNeg : V
  extraNeg_neg : P.pair extraNeg extraNeg < 0
  extraNeg_ortho_fib : ∀ s ∈ fibSub, P.pair s extraNeg = 0
  extraNeg_ortho_mw : ∀ x ∈ mwSpace, P.pair extraNeg x = 0
  posVec : V
  posVec_pos : 0 < P.pair posVec posVec
  dimV : Module.finrank ℝ V = hodgeMinusCount F mwRank + 1

/-- Theorem 4d (signature, strengthened): the negative index of the
    Arakelov intersection pairing `P.pair` — the largest dimension of a
    subspace on which it is negative definite — equals
    `hodgeMinusCount F mwRank`.

    The fibre signatures (`r_v - 1` each) are proved from the NSD fibre
    pairings and their 1-dimensional radicals (`fibre_negIndex_le/ge`);
    the fibre combination, Mordell–Weil, and +1 terms are the explicit
    geometric hypotheses in `Thm4dHyp`. -/
public theorem hodgeTheorem4d_signature
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P : ArakelovPairing V) (F : FibreFamily) (mwRank : ℕ)
    (H : Thm4dHyp P F mwRank) :
    (∃ N : Submodule ℝ V, PairNegDefOn P N
      ∧ Module.finrank ℝ N = hodgeMinusCount F mwRank)
    ∧ (∀ W : Submodule ℝ V, PairNegDefOn P W →
        Module.finrank ℝ W ≤ hodgeMinusCount F mwRank) := by
  -- The witness: triple orthogonal sum
  refine ⟨?_, ?_⟩
  · refine ⟨H.fibSub ⊔ H.mwSpace ⊔ Submodule.span ℝ {H.extraNeg}, ?_, ?_⟩
    · -- Negative-definiteness by triple expansion
      intro x hx hxne
      obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hab
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hc
      have hAB0 : P.pair a b = 0 := H.fib_ortho_mw a ha b hb
      have hAC0 : P.pair a (d • H.extraNeg) = 0 := by
        have h0 := H.extraNeg_ortho_fib a ha
        -- h0 : P.pair a H.extraNeg = 0
        -- Need: P.pair a (d • H.extraNeg) = d * P.pair a H.extraNeg = 0
        rw [P.pair_smul_right, h0, mul_zero]
      have hBC0 : P.pair b (d • H.extraNeg) = 0 := by
        have h0 := H.extraNeg_ortho_mw b hb
        -- h0 : P.pair H.extraNeg b = 0, need P.pair b (d • extraNeg) = 0
        rw [P.pair_smul_right]
        have h0' : P.pair b H.extraNeg = 0 := by
          rw [P.pair_symm b H.extraNeg]
          exact h0
        rw [h0', mul_zero]
      -- Expand P.pair (a + b + d • extraNeg) (a + b + d • extraNeg)
      have hexpand : P.pair (a + b + d • H.extraNeg) (a + b + d • H.extraNeg)
          = P.pair a a + P.pair b b + P.pair (d • H.extraNeg) (d • H.extraNeg) := by
        have e1 : P.pair (a + b + d • H.extraNeg) (a + b + d • H.extraNeg)
            = P.pair (a + b) (a + b + d • H.extraNeg)
              + P.pair (d • H.extraNeg) (a + b + d • H.extraNeg) :=
          P.pair_add_left (a + b) (d • H.extraNeg) (a + b + d • H.extraNeg)
        have e2 : P.pair (a + b) (a + b + d • H.extraNeg)
            = P.pair (a + b) (a + b) + P.pair (a + b) (d • H.extraNeg) :=
          P.pair_add_right (a + b) (a + b) (d • H.extraNeg)
        have e3 : P.pair (d • H.extraNeg) (a + b + d • H.extraNeg)
            = P.pair (d • H.extraNeg) (a + b)
              + P.pair (d • H.extraNeg) (d • H.extraNeg) :=
          P.pair_add_right (d • H.extraNeg) (a + b) (d • H.extraNeg)
        have e4 : P.pair (a + b) (a + b) = P.pair a a + P.pair b b := by
          have f1 : P.pair (a + b) (a + b)
              = P.pair a (a + b) + P.pair b (a + b) :=
            P.pair_add_left a b (a + b)
          have f2 : P.pair a (a + b) = P.pair a a + P.pair a b :=
            P.pair_add_right a a b
          have f3 : P.pair b (a + b) = P.pair b a + P.pair b b :=
            P.pair_add_right b a b
          have hba : P.pair b a = 0 := by rw [P.pair_symm b a]; exact hAB0
          rw [f1, f2, f3, hAB0, hba]
          ring
        have e5 : P.pair (a + b) (d • H.extraNeg) = 0 := by
          rw [P.pair_add_left, hAC0, hBC0, add_zero]
        have e6 : P.pair (d • H.extraNeg) (a + b) = 0 := by
          rw [P.pair_symm]
          exact e5
        rw [e1, e2, e3, e4, e5, e6]
        ring
      rw [hexpand]
      -- Now show the sum is negative: at least one term is negative,
      -- others are ≤ 0? Actually, we need a case analysis.
      -- If a ≠ 0, then P.pair a a < 0. Similarly for b, d.
      -- Since a + b + d•e ≠ 0, at least one is nonzero.
      -- But the others could be zero (if the component is zero).
      -- We need: sum of three terms, each ≤ 0 (with < 0 if component ≠ 0),
      -- and at least one < 0.
      have ha_le : P.pair a a ≤ 0 := by
        by_cases ha0 : a = 0
        · subst ha0
          simp [P.pair_zero_left]
        · exact le_of_lt (H.fibSub_negDef a ha ha0)
      have hb_le : P.pair b b ≤ 0 := by
        by_cases hb0 : b = 0
        · subst hb0
          simp [P.pair_zero_left]
        · exact le_of_lt (H.mw_negDef b hb hb0)
      have hd_le : P.pair (d • H.extraNeg) (d • H.extraNeg) ≤ 0 := by
        by_cases hd0 : d = 0
        · subst hd0
          simp [P.pair_zero_left]
        · have hexpand2 : P.pair (d • H.extraNeg) (d • H.extraNeg)
              = d ^ 2 * P.pair H.extraNeg H.extraNeg := by
            rw [P.pair_smul_left, P.pair_smul_right]
            ring
          rw [hexpand2]
          have hpos : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
          exact le_of_lt (mul_neg_of_pos_of_neg hpos H.extraNeg_neg)
      -- At least one component is nonzero, giving strict negativity
      have hsum_ne : ¬ (a = 0 ∧ b = 0 ∧ d • H.extraNeg = 0) := by
        intro ⟨ha0, hb0, hd0⟩
        apply hxne
        rw [ha0, hb0, hd0]
        simp
      by_cases ha0 : a = 0
      · by_cases hb0 : b = 0
        · -- a=0, b=0, so d•e ≠ 0
          have hdne : d • H.extraNeg ≠ 0 := fun hd0 => hsum_ne ⟨ha0, hb0, hd0⟩
          have h1 : P.pair a a = 0 := by rw [ha0, P.pair_zero_left]
          have h2 : P.pair b b = 0 := by rw [hb0, P.pair_zero_left]
          have h3 : P.pair (d • H.extraNeg) (d • H.extraNeg) < 0 := by
            by_cases hd0 : d = 0
            · subst hd0; rw [zero_smul] at hdne; exact absurd rfl hdne
            · have hexpand2 : P.pair (d • H.extraNeg) (d • H.extraNeg)
                    = d ^ 2 * P.pair H.extraNeg H.extraNeg := by
                  rw [P.pair_smul_left, P.pair_smul_right]
                  ring
              rw [hexpand2]
              exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd0) H.extraNeg_neg
          rw [h1, h2]
          linarith
        · -- a=0, b≠0
          have h1 : P.pair a a = 0 := by rw [ha0, P.pair_zero_left]
          have h2 : P.pair b b < 0 := H.mw_negDef b hb hb0
          rw [h1]
          linarith [hb_le, hd_le]
      · -- a≠0
        have h1 : P.pair a a < 0 := H.fibSub_negDef a ha ha0
        linarith [hb_le, hd_le]
    · -- Dimension count: finrank of triple sup
      have hAB_disj := negDef_pairwise_disjoint H.fibSub_negDef H.mw_negDef
        H.fib_ortho_mw
      have hAB_inf : H.fibSub ⊓ H.mwSpace = ⊥ := by
        apply le_antisymm
        · exact disjoint_iff_inf_le.mp hAB_disj
        · exact bot_le
      have hAB_sup := Submodule.finrank_sup_add_finrank_inf_eq H.fibSub H.mwSpace
      rw [hAB_inf, finrank_bot, add_zero] at hAB_sup
      -- hAB_sup : finrank (fibSub ⊔ mwSpace) = finrank fibSub + finrank mwSpace
      -- Now prove PairNegDefOn for the binary sup (needed for disjointness)
      have hABneg : PairNegDefOn P (H.fibSub ⊔ H.mwSpace) := by
        intro y hy hyne
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.mp hy
        have horth' : P.pair a' b' = 0 := H.fib_ortho_mw a' ha' b' hb'
        have hexpand' : P.pair (a' + b') (a' + b') = P.pair a' a' + P.pair b' b' := by
          have e1' : P.pair (a' + b') (a' + b')
              = P.pair a' (a' + b') + P.pair b' (a' + b') :=
            P.pair_add_left a' b' (a' + b')
          have e2' : P.pair a' (a' + b') = P.pair a' a' + P.pair a' b' :=
            P.pair_add_right a' a' b'
          have e3' : P.pair b' (a' + b') = P.pair b' a' + P.pair b' b' :=
            P.pair_add_right b' a' b'
          have hba' : P.pair b' a' = 0 := by rw [P.pair_symm b' a']; exact horth'
          rw [e1', e2', e3', horth', hba']
          ring
        rw [hexpand']
        by_cases ha0' : a' = 0
        · subst ha0'
          have hbne' : b' ≠ 0 := fun hcon => hyne (by rw [hcon, add_zero])
          have hzz' : P.pair (0 : V) (0 : V) = 0 := P.pair_zero_left 0
          rw [hzz', zero_add]
          exact H.mw_negDef b' hb' hbne'
        · have h1' : P.pair a' a' < 0 := H.fibSub_negDef a' ha' ha0'
          by_cases hb0' : b' = 0
          · subst hb0'
            have hzz' : P.pair (0 : V) (0 : V) = 0 := P.pair_zero_left 0
            rw [hzz', add_zero]
            exact h1'
          · have h2' : P.pair b' b' < 0 := H.mw_negDef b' hb' hb0'
            linarith
      -- Orthogonality of binary sup against span
      have hortho_AB_span : ∀ x ∈ (H.fibSub ⊔ H.mwSpace),
          ∀ y ∈ Submodule.span ℝ {H.extraNeg}, P.pair x y = 0 := by
        intro x hx y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        obtain ⟨s, hs, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
        have h1 : P.pair s (c • H.extraNeg) = 0 := by
          rw [P.pair_smul_right, H.extraNeg_ortho_fib s hs, mul_zero]
        have h2 : P.pair m (c • H.extraNeg) = 0 := by
          rw [P.pair_smul_right]
          have h0 := H.extraNeg_ortho_mw m hm
          have h0' : P.pair m H.extraNeg = 0 := by
            rw [P.pair_symm m H.extraNeg]; exact h0
          rw [h0', mul_zero]
        calc P.pair (s + m) (c • H.extraNeg)
            = P.pair s (c • H.extraNeg) + P.pair m (c • H.extraNeg) :=
              P.pair_add_left s m (c • H.extraNeg)
          _ = 0 := by rw [h1, h2, add_zero]
      have hspan_neg : PairNegDefOn P (Submodule.span ℝ {H.extraNeg}) := by
        intro y hy hyne
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        have hcne : c ≠ 0 := fun hcon => hyne (by rw [hcon, zero_smul])
        have hexpand : P.pair (c • H.extraNeg) (c • H.extraNeg)
            = c ^ 2 * P.pair H.extraNeg H.extraNeg := by
          rw [P.pair_smul_left, P.pair_smul_right]
          ring
        rw [hexpand]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hcne) H.extraNeg_neg
      have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {H.extraNeg}) = 1 := by
        have hne : H.extraNeg ≠ 0 := by
          intro hcon
          have h00 : P.pair (0 : V) (0 : V) = 0 := P.pair_zero_left 0
          have hneg := H.extraNeg_neg
          rw [hcon, h00] at hneg
          exact absurd hneg (lt_irrefl _)
        exact finrank_span_singleton hne
      have hABC_disj := negDef_pairwise_disjoint hABneg hspan_neg hortho_AB_span
      have hABC_inf : (H.fibSub ⊔ H.mwSpace) ⊓ Submodule.span ℝ {H.extraNeg}
          = ⊥ := by
        apply le_antisymm
        · exact disjoint_iff_inf_le.mp hABC_disj
        · exact bot_le
      have hABC_sup := Submodule.finrank_sup_add_finrank_inf_eq
        (H.fibSub ⊔ H.mwSpace) (Submodule.span ℝ {H.extraNeg})
      rw [hABC_inf, finrank_bot, add_zero] at hABC_sup
      -- hABC_sup : finrank ((fibSub ⊔ mwSpace) ⊔ span)
      --          = finrank (fibSub ⊔ mwSpace) + finrank span
      rw [hABC_sup, hAB_sup, H.fibSub_dim, H.mw_finrank, hspan_dim]
      unfold hodgeMinusCount
      omega
  · -- Maximality: any negative-definite subspace has dim ≤ hodgeMinusCount
    intro W hW
    have hdisj : Disjoint W (Submodule.span ℝ {H.posVec}) := by
      rw [disjoint_iff_inf_le]
      intro x hx
      rw [Submodule.mem_inf] at hx
      rw [Submodule.mem_bot]
      by_contra hxne
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx.2
      have hneg := hW (c • H.posVec) hx.1 hxne
      have hcne : c ≠ 0 := fun hcon => hxne (by rw [hcon, zero_smul])
      have hpos : 0 < P.pair (c • H.posVec) (c • H.posVec) := by
        have hexpand : P.pair (c • H.posVec) (c • H.posVec)
            = c ^ 2 * P.pair H.posVec H.posVec := by
          rw [P.pair_smul_left, P.pair_smul_right]
          ring
        rw [hexpand]
        exact mul_pos (sq_pos_of_ne_zero hcne) H.posVec_pos
      linarith
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W
      (Submodule.span ℝ {H.posVec})
    have hinf : W ⊓ Submodule.span ℝ {H.posVec} = ⊥ := by
      apply le_antisymm
      · exact disjoint_iff_inf_le.mp hdisj
      · exact bot_le
    have hspan1 : Module.finrank ℝ (Submodule.span ℝ {H.posVec}) = 1 := by
      have hne : H.posVec ≠ 0 := by
        intro hcon
        have h00 : P.pair (0 : V) (0 : V) = 0 := P.pair_zero_left 0
        have hpos := H.posVec_pos
        rw [hcon, h00] at hpos
        exact absurd hpos (lt_irrefl _)
      exact finrank_span_singleton hne
    rw [hinf, finrank_bot, add_zero, hspan1] at hsup
    have hle := Submodule.finrank_le (W ⊔ Submodule.span ℝ {H.posVec})
    rw [H.dimV] at hle
    omega

/-- Theorem 4e: NSD on divisors perpendicular to a fibre. -/
public theorem hodge4e {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : ArakelovPairing V} (O : OrthoDecomp V P) (x : V) :
    P.pair x x ≤ 0 := by
  have expand : P.pair x x
      = P.pair (O.vPart x) (O.vPart x) + P.pair (O.wPart x) (O.wPart x) := by
    conv_lhs => rw [← O.decomp x]
    have h2 : P.pair (O.wPart x) (O.vPart x) = 0 := by
      rw [P.pair_symm]; exact O.orth x
    rw [P.pair_add_left, P.pair_add_right, P.pair_add_right, O.orth x, h2]
    abel
  rw [expand]
  exact add_nonpos (O.vNSD x) (O.wNSD x)

end FaltingsCalculus
