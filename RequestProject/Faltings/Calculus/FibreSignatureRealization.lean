import RequestProject.Faltings.Calculus.FibrePairingRealization
import RequestProject.Faltings.Calculus.HodgeIndex_ThmDE
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Faltings 1984, Theorem 4(d): the actual signature computation

From the actual `ZariskiFibreFamily`, this module:
- builds the `ArakelovPairing` on divisors;
- constructs the isometric embeddings `emb v` of each fibre's coefficient
  space (with `emb_isom` proved from bilinearity, `emb_inj` from the
  kernel analysis, `emb_ortho` for distinct fibres);
- transports the per-fibre negative-definite subspaces (`fibre_negIndex_ge`)
  to the divisor space and assembles `fibSub` with its dimension
  `∑_v (r_v - 1)`;
- packages the remaining inputs (Mordell–Weil, the +1 term, the ample
  direction, the ambient dimension) as the explicit `SignatureInput` and
  applies `hodgeTheorem4d_signature` to compute the actual negative index.

Remaining named inputs: `SignatureInput`'s `mwSpace` (Theorem 4c),
`extraNeg` (p.407 +1 term), `posVec` (ample direction), `dimV`
(ambient dimension), plus the family's geometric inputs.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings.Arithmetic
open FaltingsCalculus

variable {X : Formal.ArithmeticSurface} {Div : Type} [AddCommGroup Div]
  [Module ℝ Div] [FiniteDimensional ℝ Div]
variable {S : Formal.ArakelovSetup X Div}
variable (F : ZariskiFibreFamily S)

/-- The abstract Arakelov pairing from the setup. -/
def ZariskiFibreFamily.toArakelovPairing (_F : ZariskiFibreFamily S) :
    ArakelovPairing Div :=
  { pair := S.pair,
    pair_symm := fun x y => S.symm x y,
    pair_add_left := fun x y z => S.add_left x y z,
    pair_smul_left := fun c x y => S.smul_left c x y }

/-- The rescaled component divisors, indexed by `Fin n`. -/
def ZariskiFibreFamily.rescaledComp (v : F.Place) :
    Fin (F.toFibreFamily.rank v) → Div :=
  fun i => (F.fibre v).finMult i •
    (F.fibre v).comp ((Fintype.equivFin (F.fibre v).ι).symm i)

/-- The isometric embedding of the fibre coefficient space. -/
def ZariskiFibreFamily.emb (v : F.Place) :
    (Fin (F.toFibreFamily.rank v) → ℝ) →ₗ[ℝ] Div where
  toFun := fun b => ∑ i, b i • F.rescaledComp v i
  map_add' := by
    intro b c
    show ∑ i, (b i + c i) • F.rescaledComp v i = _
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib]
  map_smul' := by
    intro r b
    show ∑ i, (r • b) i • F.rescaledComp v i = r • ∑ i, b i • F.rescaledComp v i
    simp_rw [Pi.smul_apply, smul_eq_mul]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul]

/-- Bilinearity helper: left distribution over `Fin n` sums. -/
theorem pair_sum_smul_left_fin {n : ℕ} (b : Fin n → ℝ)
    (d : Fin n → Div) (E : Div) :
    S.pair (∑ i, b i • d i) E = ∑ i, b i * S.pair (d i) E := by
  have h : ∀ s : Finset (Fin n),
      S.pair (∑ i ∈ s, b i • d i) E = ∑ i ∈ s, b i * S.pair (d i) E := by
    intro s
    induction s using Finset.induction with
    | empty => simp [S.toCalcPairing.pair_zero_left]
    | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, S.add_left, ih,
          S.smul_left]
  exact h Finset.univ

/-- Bilinearity helper: right distribution over `Fin n` sums. -/
theorem pair_sum_smul_right_fin {n : ℕ} (D : Div) (c : Fin n → ℝ)
    (d : Fin n → Div) :
    S.pair D (∑ k, c k • d k) = ∑ k, c k * S.pair D (d k) := by
  have h : ∀ s : Finset (Fin n),
      S.pair D (∑ k ∈ s, c k • d k)
        = ∑ k ∈ s, c k * S.pair D (d k) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty]
        rw [S.symm]
        exact S.toCalcPairing.pair_zero_left D
    | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has,
          S.toCalcPairing.add_right, ih, S.toCalcPairing.smul_right]
  exact h Finset.univ

/-- The rescaled components pair as the actual fibre matrix. -/
theorem ZariskiFibreFamily.rescaledComp_pair (v : F.Place)
    (j k : Fin (F.toFibreFamily.rank v)) :
    S.pair (F.rescaledComp v j) (F.rescaledComp v k)
      = (F.toFibreFamily.fibre v).M j k := by
  simp only [ZariskiFibreFamily.rescaledComp, S.smul_left,
    S.toCalcPairing.smul_right, ZariskiFibreFamily.toFibreFamily,
    WeightedZariskiFibreData.toFibrePairing, scaledFibreMatrix,
    WeightedZariskiFibreData.finMat, WeightedZariskiFibreData.mat]
  ring

/-- The embedding is isometric for the actual fibre pairing. -/
theorem ZariskiFibreFamily.emb_isom (v : F.Place)
    (b c : Fin (F.toFibreFamily.rank v) → ℝ) :
    F.toArakelovPairing.pair (F.emb v b) (F.emb v c)
      = fibPair (F.toFibreFamily.fibre v).M b c := by
  show S.pair _ _ = _
  rw [show (F.emb v b) = ∑ i, b i • F.rescaledComp v i from rfl,
    show (F.emb v c) = ∑ k, c k • F.rescaledComp v k from rfl,
    pair_sum_smul_left_fin]
  unfold fibPair
  apply Finset.sum_congr rfl
  intro j _
  rw [pair_sum_smul_right_fin _ c, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [F.rescaledComp_pair v j k]
  ring

/-- Embeddings of distinct fibres are orthogonal. -/
theorem ZariskiFibreFamily.emb_ortho (v w : F.Place) (hvw : v ≠ w)
    (b : Fin (F.toFibreFamily.rank v) → ℝ)
    (c : Fin (F.toFibreFamily.rank w) → ℝ) :
    F.toArakelovPairing.pair (F.emb v b) (F.emb w c) = 0 := by
  show S.pair _ _ = 0
  rw [show (F.emb v b) = ∑ i, b i • F.rescaledComp v i from rfl,
    show (F.emb w c) = ∑ k, c k • F.rescaledComp w k from rfl,
    pair_sum_smul_left_fin]
  apply Finset.sum_eq_zero
  intro j _
  have hinner : S.pair (F.rescaledComp v j)
      (∑ k, c k • F.rescaledComp w k) = 0 := by
    rw [pair_sum_smul_right_fin]
    apply Finset.sum_eq_zero
    intro k _
    have h0 : S.pair (F.rescaledComp v j) (F.rescaledComp w k) = 0 := by
      show S.pair ((F.fibre v).finMult j • _)
        ((F.fibre w).finMult k • _) = 0
      rw [S.smul_left, S.toCalcPairing.smul_right,
        F.cross_orth v w hvw _ _, mul_zero, mul_zero]
    rw [h0, mul_zero]
  rw [hinner, mul_zero]

/-- The embedding is injective: kernel analysis via the fibre matrix. -/
theorem ZariskiFibreFamily.emb_eq_zero_imp_eq_zero (v : F.Place)
    (b : Fin (F.toFibreFamily.rank v) → ℝ) (hb : F.emb v b = 0) :
    b = 0 := by
  classical
  have hfib : F.toFibreFamily.fibre v = (F.fibre v).toFibrePairing := rfl
  have hconn : ∀ i j, MatrixReachable (F.toFibreFamily.fibre v).M i j := by
    rw [hfib]
    exact fun i j => (F.fibre v).scaled_connected i j
  set M := (F.toFibreFamily.fibre v).M with hMdef
  -- Step 1: the fibre operator kills `b`.
  have hpair0 : ∀ k, S.pair (F.emb v b) (F.rescaledComp v k) = 0 := by
    intro k
    rw [hb]
    exact S.toCalcPairing.pair_zero_left _
  have hexpand : ∀ k, S.pair (F.emb v b) (F.rescaledComp v k)
      = ∑ i, b i * S.pair (F.rescaledComp v i) (F.rescaledComp v k) := by
    intro k
    show S.pair (∑ i, b i • F.rescaledComp v i) (F.rescaledComp v k) = _
    rw [pair_sum_smul_left_fin]
  have hoper : fibreOper M b = 0 := by
    funext k
    show ∑ i, M k i * b i = 0
    have h2 : ∑ i, b i * S.pair (F.rescaledComp v i) (F.rescaledComp v k)
        = 0 := by rw [← hexpand k]; exact hpair0 k
    have h3 : ∀ i, M k i * b i
        = b i * S.pair (F.rescaledComp v i) (F.rescaledComp v k) := by
      intro i
      have hsym : M k i = M i k := (F.toFibreFamily.fibre v).symm k i
      rw [F.rescaledComp_pair v i k, hsym]
      ring
    calc ∑ i, M k i * b i
        = ∑ i, b i * S.pair (F.rescaledComp v i) (F.rescaledComp v k) :=
          Finset.sum_congr rfl (fun i _ => h3 i)
      _ = 0 := h2
  -- Step 2: the quadratic form vanishes.
  have hquad : componentIntersection M b b = 0 := by
    have hsym : ∀ i j, M i j = M j i := (F.toFibreFamily.fibre v).symm
    have hzero : ∀ i, ∑ j, M j i * b j = 0 := by
      intro i
      have hcon := congrFun hoper i
      rw [fibreOper_apply] at hcon
      calc ∑ j, M j i * b j = ∑ j, M i j * b j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [(hsym j i).symm]
        _ = 0 := hcon
    unfold componentIntersection
    calc ∑ i, ∑ j, b i * M i j * b j
        = ∑ i, b i * (∑ j, M j i * b j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [hsym j i]
          ring
      _ = 0 := by
          simp_rw [hzero, mul_zero]
          exact Finset.sum_const_zero
  -- Step 3: `b` is constant.
  obtain ⟨t, ht⟩ :=
    (componentIntersection_zero_iff_fibre M
      (F.toFibreFamily.fibre v).symm
      (F.toFibreFamily.fibre v).rowSum
      (F.toFibreFamily.fibre v).offDiag_nonneg
      hconn
      ⟨0, F.toFibreFamily.rankPos v⟩ b).mp hquad
  -- Step 4: `emb v b = t • fibreDiv`, so `t = 0`.
  have hemb : F.emb v b = t • (F.fibre v).fibreDiv := by
    show ∑ i, b i • F.rescaledComp v i = _
    have hsum : (∑ i, b i • F.rescaledComp v i)
        = ∑ _i : Fin (F.toFibreFamily.rank v), t • F.rescaledComp v _i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ht i]
    rw [hsum, ← Finset.smul_sum]
    congr 1
    show ∑ i : Fin (F.toFibreFamily.rank v),
        (F.fibre v).finMult i •
          (F.fibre v).comp ((Fintype.equivFin (F.fibre v).ι).symm i)
        = ∑ i' : (F.fibre v).ι, (F.fibre v).mult i' • (F.fibre v).comp i'
    have h := (Equiv.sum_comp (Fintype.equivFin (F.fibre v).ι).symm
      (fun i' : (F.fibre v).ι =>
        (F.fibre v).mult i' • (F.fibre v).comp i')).symm
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [hemb] at hb
  have ht0 : t = 0 := by
    by_contra hne
    have hfib : (F.fibre v).fibreDiv = 0 := by
      have h3 : t⁻¹ • (t • (F.fibre v).fibreDiv) = t⁻¹ • (0 : Div) :=
        congrArg (fun x : Div => t⁻¹ • x) hb
      rw [← mul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h3
      exact h3
    exact F.fibre_ne_zero v hfib
  funext i
  rw [ht i, ht0]
  rfl

theorem ZariskiFibreFamily.emb_inj (v : F.Place) :
    Function.Injective (F.emb v) := by
  intro b1 b2 h
  have hsub : F.emb v (b1 - b2) = 0 := by rw [map_sub, h, sub_self]
  have h0 := F.emb_eq_zero_imp_eq_zero v (b1 - b2) hsub
  exact sub_eq_zero.mp h0

/-- Orthogonal sum of negative-definite subspaces is negative-definite. -/
theorem pairNegDefOn_sup {P : ArakelovPairing Div} (A B : Submodule ℝ Div)
    (hA : PairNegDefOn P A) (hB : PairNegDefOn P B)
    (ho : ∀ x ∈ A, ∀ y ∈ B, P.pair x y = 0) :
    PairNegDefOn P (A + B) := by
  intro x hx hxne
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have horth : P.pair a b = 0 := ho a ha b hb
  have hexpand : P.pair (a + b) (a + b) = P.pair a a + P.pair b b := by
    have e1 : P.pair (a + b) (a + b)
        = P.pair a (a + b) + P.pair b (a + b) :=
      P.pair_add_left a b (a + b)
    have e2 : P.pair a (a + b) = P.pair a a + P.pair a b :=
      P.pair_add_right a a b
    have e3 : P.pair b (a + b) = P.pair b a + P.pair b b :=
      P.pair_add_right b a b
    have hba : P.pair b a = 0 := by rw [P.pair_symm b a]; exact horth
    rw [e1, e2, e3, horth, hba]
    ring
  rw [hexpand]
  by_cases ha0 : a = 0
  · subst ha0
    have hbne : b ≠ 0 := fun hcon => hxne (by rw [hcon, add_zero])
    have hzz : P.pair (0 : Div) (0 : Div) = 0 := P.pair_zero_left 0
    rw [hzz, zero_add]
    exact hB b hb hbne
  · have h1 : P.pair a a < 0 := hA a ha ha0
    by_cases hb0 : b = 0
    · subst hb0
      have hzz : P.pair (0 : Div) (0 : Div) = 0 := P.pair_zero_left 0
      rw [hzz, add_zero]
      exact h1
    · have h2 : P.pair b b < 0 := hB b hb hb0
      linarith

/-- Dimension adds for orthogonal negative-definite sums. -/
theorem finrank_sup_of_orth_negDef [FiniteDimensional ℝ Div]
    {P : ArakelovPairing Div} (A B : Submodule ℝ Div)
    (hA : PairNegDefOn P A) (hB : PairNegDefOn P B)
    (ho : ∀ x ∈ A, ∀ y ∈ B, P.pair x y = 0) :
    Module.finrank ℝ (A + B)
      = Module.finrank ℝ A + Module.finrank ℝ B := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hdisj := negDef_pairwise_disjoint hA hB ho
  have hinf : A ⊓ B = ⊥ := by
    apply le_antisymm
    · exact disjoint_iff_inf_le.mp hdisj
    · exact bot_le
  rw [hinf, finrank_bot, add_zero] at hsup
  exact hsup

/-- `finrank` is preserved under injective linear maps. -/
theorem finrank_map_of_injective {n : ℕ}
    (f : (Fin n → ℝ) →ₗ[ℝ] Div) (hf : Function.Injective f)
    (W : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (Submodule.map f W) = Module.finrank ℝ W := by
  classical
  let f' : W →ₗ[ℝ] Div := f.domRestrict W
  have hker : LinearMap.ker f' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    show (x : Fin n → ℝ) = 0
    apply hf
    have h1 : f (x : Fin n → ℝ) = 0 := hx
    rw [h1, map_zero]
  have hrange : LinearMap.range f' = Submodule.map f W := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hxW, rfl⟩
      exact ⟨⟨x, hxW⟩, rfl⟩
  have e := LinearEquiv.ofInjective f' (LinearMap.ker_eq_bot.mp hker)
  calc Module.finrank ℝ (Submodule.map f W)
      = Module.finrank ℝ (LinearMap.range f') := by rw [hrange]
    _ = Module.finrank ℝ W := (LinearEquiv.finrank_eq e).symm

/-- A vector orthogonal to each summand is orthogonal to the sum. -/
theorem ZariskiFibreFamily.pair_orth_sum (x : Div)
    (p : F.Place → Submodule ℝ Div) :
    ∀ (s : Finset F.Place),
      (∀ v ∈ s, ∀ y ∈ p v, F.toArakelovPairing.pair x y = 0) →
      ∀ {y : Div}, y ∈ ∑ v ∈ s, p v →
      F.toArakelovPairing.pair x y = 0 := by
  intro s
  induction s using Finset.induction with
  | empty =>
      intro h y hy
      simp only [Finset.sum_empty] at hy
      rw [hy, F.toArakelovPairing.pair_symm]
      exact F.toArakelovPairing.pair_zero_left x
  | @insert a s has ih =>
      intro h y hy
      rw [Finset.sum_insert has, Submodule.add_eq_sup] at hy
      obtain ⟨ya, hya, ys, hys, rfl⟩ := Submodule.mem_sup.mp hy
      rw [F.toArakelovPairing.pair_add_right]
      have h1 := h a (Finset.mem_insert_self a s) ya hya
      have h2 := ih (fun v hvs => h v (Finset.mem_insert_of_mem hvs)) hys
      rw [h1, h2, add_zero]

/-- The per-fibre negative-definite subspace from `fibre_negIndex_ge`. -/
noncomputable def ZariskiFibreFamily.negDefSub (v : F.Place) :
    Submodule ℝ (Fin (F.toFibreFamily.rank v) → ℝ) :=
  (fibre_negIndex_ge (F.toFibreFamily.fibre v)
    (F.fibre v).toFibrePairing_connected
    (F.toFibreFamily.rankPos v)).choose

theorem ZariskiFibreFamily.negDefSub_dim (v : F.Place) :
    Module.finrank ℝ (F.negDefSub v) = F.toFibreFamily.rank v - 1 :=
  ((fibre_negIndex_ge (F.toFibreFamily.fibre v)
    (F.fibre v).toFibrePairing_connected
    (F.toFibreFamily.rankPos v)).choose_spec).1

theorem ZariskiFibreFamily.negDefSub_neg (v : F.Place) :
    NegDefOn (F.toFibreFamily.fibre v).M (F.negDefSub v) :=
  ((fibre_negIndex_ge (F.toFibreFamily.fibre v)
    (F.fibre v).toFibrePairing_connected
    (F.toFibreFamily.rankPos v)).choose_spec).2

/-- The per-fibre image submodule. -/
def ZariskiFibreFamily.fibMap (F : ZariskiFibreFamily S) (v : F.Place) :
    Submodule ℝ Div :=
  Submodule.map (F.emb v) (F.negDefSub v)

/-- The combined fibre negative-definite subspace. -/
def ZariskiFibreFamily.fibSub (F : ZariskiFibreFamily S) : Submodule ℝ Div :=
  Finset.sup Finset.univ (F.fibMap)

/-- The combined subspace is negative-definite of dimension `∑_v (r_v - 1)`. -/
theorem ZariskiFibreFamily.fibSub_aux (s : Finset F.Place) :
    PairNegDefOn F.toArakelovPairing
        (Finset.sup s (F.fibMap) : Submodule ℝ Div)
      ∧ Module.finrank ℝ (Finset.sup s (F.fibMap) : Submodule ℝ Div)
        = ∑ v ∈ s, (F.toFibreFamily.rank v - 1) := by
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sup_empty, Finset.sum_empty, finrank_bot]
      refine ⟨?_, rfl⟩
      intro x hx hxne
      rw [Submodule.mem_bot] at hx
      exact absurd hx hxne
  | @insert a s has ih =>
      obtain ⟨ihneg, ihdim⟩ := ih
      rw [Finset.sup_insert, Finset.sum_insert has]
      set A := F.fibMap a with hAdef
      set B := Finset.sup s (F.fibMap) with hBdef
      have hAneg : PairNegDefOn F.toArakelovPairing A := by
        intro y hy hyne
        rw [hAdef, ZariskiFibreFamily.fibMap] at hy
        obtain ⟨b, hbW, rfl⟩ := Submodule.mem_map.mp hy
        have hbne : b ≠ 0 := by
          intro hcon
          apply hyne
          rw [hcon, map_zero]
        have hlt := F.negDefSub_neg a b hbW hbne
        have hisom := F.emb_isom a b b
        show F.toArakelovPairing.pair (F.emb a b) (F.emb a b) < 0
        rw [hisom]
        exact hlt
      have horth : ∀ x ∈ A, ∀ y ∈ B,
          F.toArakelovPairing.pair x y = 0 := by
        intro x hx y hy
        rw [hAdef, ZariskiFibreFamily.fibMap] at hx
        obtain ⟨b, hbW, rfl⟩ := Submodule.mem_map.mp hx
        apply F.pair_orth_sum (F.emb a b)
          (fun v => Submodule.map (F.emb v) (F.negDefSub v))
        · intro v hvs z hz
          obtain ⟨c, hcW, rfl⟩ := Submodule.mem_map.mp hz
          have hne : a ≠ v := fun heq => has (heq ▸ hvs)
          exact F.emb_ortho a v hne b c
        · exact hy
      have hdimA : Module.finrank ℝ A = F.toFibreFamily.rank a - 1 := by
        rw [hAdef, ZariskiFibreFamily.fibMap,
          finrank_map_of_injective (F.emb a) (F.emb_inj a),
          F.negDefSub_dim a]
      have hsup_neg := pairNegDefOn_sup A B hAneg ihneg horth
      have hsup_dim := finrank_sup_of_orth_negDef A B hAneg ihneg horth
      rw [← Submodule.add_eq_sup]
      refine ⟨hsup_neg, ?_⟩
      rw [hsup_dim, hdimA, ihdim]

theorem ZariskiFibreFamily.fibSub_negDef :
    PairNegDefOn F.toArakelovPairing F.fibSub :=
  (F.fibSub_aux Finset.univ).1

theorem ZariskiFibreFamily.fibSub_dim :
    Module.finrank ℝ F.fibSub
      = ∑ v : F.Place, (F.toFibreFamily.rank v - 1) :=
  (F.fibSub_aux Finset.univ).2

/-- The remaining signature inputs: Mordell–Weil (4c), the +1 term,
the ample direction, and the ambient dimension. -/
structure SignatureInput (S : Formal.ArakelovSetup X Div)
    (F : ZariskiFibreFamily S) where
  mwRank : ℕ
  mwSpace : Submodule ℝ Div
  mw_finrank : Module.finrank ℝ mwSpace = mwRank
  mw_negDef : PairNegDefOn F.toArakelovPairing mwSpace
  fib_ortho_mw : ∀ s ∈ F.fibSub, ∀ x ∈ mwSpace,
    F.toArakelovPairing.pair s x = 0
  extraNeg : Div
  extraNeg_neg : F.toArakelovPairing.pair extraNeg extraNeg < 0
  extraNeg_ortho_fib : ∀ s ∈ F.fibSub,
    F.toArakelovPairing.pair s extraNeg = 0
  extraNeg_ortho_mw : ∀ x ∈ mwSpace,
    F.toArakelovPairing.pair extraNeg x = 0
  posVec : Div
  posVec_pos : 0 < F.toArakelovPairing.pair posVec posVec
  dimV : Module.finrank ℝ Div
    = hodgeMinusCount F.toFibreFamily mwRank + 1

/-- Assemble the full `Thm4dHyp` from actual geometry plus `SignatureInput`. -/
def SignatureInput.toThm4dHyp (SI : SignatureInput S F) :
    Thm4dHyp F.toArakelovPairing F.toFibreFamily SI.mwRank where
  emb := F.emb
  emb_inj := F.emb_inj
  emb_isom := F.emb_isom
  emb_ortho := F.emb_ortho
  fibSub := F.fibSub
  fibSub_negDef := F.fibSub_negDef
  fibSub_dim := F.fibSub_dim
  mwSpace := SI.mwSpace
  mw_finrank := SI.mw_finrank
  mw_negDef := SI.mw_negDef
  fib_ortho_mw := SI.fib_ortho_mw
  extraNeg := SI.extraNeg
  extraNeg_neg := SI.extraNeg_neg
  extraNeg_ortho_fib := SI.extraNeg_ortho_fib
  extraNeg_ortho_mw := SI.extraNeg_ortho_mw
  posVec := SI.posVec
  posVec_pos := SI.posVec_pos
  dimV := SI.dimV

/-- Theorem 4(d), actual signature computation: the negative index of the
Arakelov intersection pairing equals `hodgeMinusCount`. The fibre part is
now actual geometry; MW/+1/ample/dimension remain explicit inputs. -/
theorem SignatureInput.actual_hodgeTheorem4d_signature
    (SI : SignatureInput S F) :
    (∃ N : Submodule ℝ Div, PairNegDefOn F.toArakelovPairing N
      ∧ Module.finrank ℝ N = hodgeMinusCount F.toFibreFamily SI.mwRank)
    ∧ (∀ W : Submodule ℝ Div, PairNegDefOn F.toArakelovPairing W →
        Module.finrank ℝ W ≤ hodgeMinusCount F.toFibreFamily SI.mwRank) :=
  hodgeTheorem4d_signature F.toArakelovPairing F.toFibreFamily SI.mwRank
    SI.toThm4dHyp

end ArithCoh.Faltings.Calculus
