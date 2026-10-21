import Mathlib

/-!
# Conjugacy of extensions of a valuation in a Galois extension

Let `Ω / E` be a (possibly infinite) Galois extension and `V₁, V₂` valuation subrings of `Ω`
with the same restriction to `E`.  Then some `τ ∈ Gal(Ω / E)` carries `V₁` onto `V₂`
(`exists_algEquiv_mem_iff`).

Proof.
* (Newton elements) If `f ∈ A[X]` (not necessarily monic) and `f(x) = 0`, then every
  `(divX^[k] f)(x) = c_k + c_{k+1} x + ⋯` is integral over `A`
  (`isIntegral_aeval_divX_iterate`).
* (A valuation is determined by its centre) If `Ω / E` is algebraic and two valuation subrings
  `V, V'` of `Ω` have the same restriction `W` to `E` and the same non-units among the elements
  of `Ω` integral over `W`, then `V ≤ V'` (`le_of_center`).
* (Transitivity) The Galois group, a profinite group, acts transitively on the primes of the
  integral closure of `W` above the maximal ideal of `W`
  (`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).

Everything here is ordinary valuation theory; there is no IUT content.
-/

open Polynomial

namespace Iut.SourceFaithful.ValuationConjugacy

section Newton

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]

theorem natDegree_divX_iterate (f : A[X]) (k : ℕ) :
    (divX^[k] f).natDegree = f.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_divX_eq_natDegree_tsub_one, ih]; omega

theorem coeff_divX_iterate (f : A[X]) (k m : ℕ) : (divX^[k] f).coeff m = f.coeff (m + k) := by
  induction k generalizing f m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_divX]
    ring_nf

theorem aeval_divX_iterate_succ (f : A[X]) (x : L) (k : ℕ) :
    aeval x (divX^[k] f) = algebraMap A L (f.coeff k) + x * aeval x (divX^[k+1] f) := by
  conv_lhs => rw [← divX_mul_X_add (divX^[k] f)]
  rw [Function.iterate_succ_apply', coeff_divX_iterate, zero_add]
  simp only [map_add, map_mul, aeval_X, aeval_C]
  ring

theorem pow_mul_aeval_divX_iterate (f : A[X]) (x : L) (hf : aeval x f = 0) (k : ℕ) :
    x ^ k * aeval x (divX^[k] f) =
      -∑ i ∈ Finset.range k, algebraMap A L (f.coeff i) * x ^ i := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := aeval_divX_iterate_succ f x k
    rw [Finset.sum_range_succ, neg_add, ← ih, h]
    ring

/-- **Newton elements are integral.** For a (not necessarily monic) relation `f(x) = 0` with
`f ∈ A[X]` of positive degree, each `(divX^[k] f)(x)` is integral over `A`. -/
theorem isIntegral_aeval_divX_iterate (f : A[X]) (x : L) (hf : aeval x f = 0)
    (hn : 0 < f.natDegree) (k : ℕ) : IsIntegral A (aeval x (divX^[k] f)) := by
  set n := f.natDegree
  set e := aeval x (divX^[k] f)
  let N : Submodule A L := Submodule.span A (Set.range fun j : Fin n => x ^ (j : ℕ))
  have hmem : ∀ j < n, x ^ j ∈ N := fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  refine isIntegral_of_smul_mem_submodule N ?_ ?_ e ?_
  · intro h
    have : x ^ 0 ∈ N := hmem 0 hn
    rw [h, Submodule.mem_bot, pow_zero] at this
    exact one_ne_zero this
  · exact Submodule.fg_span (Set.finite_range _)
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨j, hj⟩, rfl⟩ := hy
      change e * x ^ j ∈ N
      by_cases hjk : j < k
      · have : e * x ^ j = ∑ m ∈ Finset.range ((divX^[k] f).natDegree + 1),
            (divX^[k] f).coeff m • x ^ (m + j) := by
          simp only [e, aeval_eq_sum_range, Finset.sum_mul, smul_mul_assoc, pow_add]
        rw [this]
        refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (hmem _ ?_)
        rw [Finset.mem_range, natDegree_divX_iterate] at hm
        omega
      · have h := pow_mul_aeval_divX_iterate f x hf k
        have : e * x ^ j = -∑ i ∈ Finset.range k, f.coeff i • x ^ (i + (j - k)) := by
          have hj' : x ^ j = x ^ k * x ^ (j - k) := by rw [← pow_add]; congr 1; omega
          rw [hj', ← mul_assoc, mul_comm e, h, neg_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, pow_add, mul_assoc]
        rw [this]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
          Submodule.smul_mem _ _ (hmem _ ?_))
        rw [Finset.mem_range] at hi
        omega
    | zero => simp
    | add y z _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy

end Newton

section Center

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

/-- Non-units of `V` among the elements of `E` are determined by the restriction of `V`. -/
theorem algebraMap_mem_nonunits_iff (V : ValuationSubring L) (e : E) :
    algebraMap E L e ∈ V.nonunits ↔ e = 0 ∨ e⁻¹ ∉ V.comap (algebraMap E L) := by
  rw [V.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero_iff _ (algebraMap E L).injective]

/-- **A valuation of an algebraic extension is determined by its centre on the integral
closure.** If `L / E` is algebraic, `V, V'` are valuation subrings of `L` with the same
restriction `W` to `E`, and an element of `L` integral over `W` is a non-unit of `V` iff it is a
non-unit of `V'`, then `V ≤ V'`. -/
theorem le_of_center [Algebra.IsAlgebraic E L] (V V' : ValuationSubring L)
    (h : V.comap (algebraMap E L) = V'.comap (algebraMap E L))
    (hc : ∀ b : L, IsIntegral (V.comap (algebraMap E L)) b →
      (b ∈ V.nonunits ↔ b ∈ V'.nonunits)) :
    V ≤ V' := by
  classical
  set W := V.comap (algebraMap E L) with hW
  intro x hx
  by_contra hx'
  have hv'x : 1 < V'.valuation x := by
    rw [← not_le, V'.valuation_le_one_iff]; exact hx'
  have hvx : V.valuation x ≤ 1 := (V.valuation_le_one_iff x).2 hx
  -- an algebraic relation, normalized to have coefficients in `W`, one of them equal to `1`
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E) x
  obtain ⟨i0, hi0, hmax⟩ := p.support.exists_max_image (fun i => W.valuation (p.coeff i))
    (nonempty_support_iff.mpr hp0)
  set c := p.coeff i0 with hcdef
  have hc0 : c ≠ 0 := mem_support_iff.mp hi0
  have hvc : W.valuation c ≠ 0 := by rwa [Valuation.ne_zero_iff]
  set q : E[X] := C c⁻¹ * p with hqdef
  have hq : ∀ i, q.coeff i ∈ W := by
    intro i
    rw [hqdef, coeff_C_mul, ← W.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hi : i ∈ p.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.mpr hvc)).2 (hmax i hi)
    · rw [notMem_support_iff.mp hi]; simp
  have hqi0 : q.coeff i0 = 1 := by rw [hqdef, coeff_C_mul, ← hcdef, inv_mul_cancel₀ hc0]
  obtain ⟨f, hfq⟩ : ∃ f : W[X], f.map (algebraMap W E) = q := by
    have : q ∈ lifts (algebraMap W E) :=
      (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, hq n⟩, rfl⟩
    exact this
  have hcoeff : ∀ i, algebraMap W L (f.coeff i) = algebraMap E L (q.coeff i) := by
    intro i
    rw [← hfq, coeff_map, ← IsScalarTower.algebraMap_apply]
  have hfx : aeval x f = 0 := by
    rw [← aeval_map_algebraMap E, hfq, hqdef, map_mul, aeval_C, hpx, mul_zero]
  have hinj : Function.Injective (algebraMap W L) := by
    rw [IsScalarTower.algebraMap_eq W E L]
    exact (algebraMap E L).injective.comp Subtype.val_injective
  have hn : 0 < f.natDegree := by
    by_contra hn0
    have hf0 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    rw [hf0, aeval_C] at hfx
    have h1 : f.coeff 0 = 0 := hinj (by rw [hfx, map_zero])
    rw [h1, map_zero] at hf0
    rw [hf0, Polynomial.map_zero] at hfq
    rw [← hfq, coeff_zero] at hqi0
    exact zero_ne_one hqi0
  -- the largest index whose coefficient is a unit of `W`
  let U : ℕ → Prop := fun i => q.coeff i ≠ 0 ∧ (q.coeff i)⁻¹ ∈ W
  have hU0 : i0 ∈ (Finset.range (q.natDegree + 1)).filter U := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), ?_, ?_⟩
    · exact le_natDegree_of_ne_zero (by rw [hqi0]; exact one_ne_zero)
    · rw [hqi0]; exact one_ne_zero
    · rw [hqi0, inv_one]; exact W.one_mem
  set k := ((Finset.range (q.natDegree + 1)).filter U).max' ⟨i0, hU0⟩ with hkdef
  have hkU : U k := (Finset.mem_filter.1 (Finset.max'_mem _ ⟨i0, hU0⟩)).2
  have hbig : ∀ j, k < j → (q.coeff j = 0 ∨ (q.coeff j)⁻¹ ∉ W) := by
    intro j hj
    by_cases hjd : j ≤ q.natDegree
    · by_contra hcon
      push Not at hcon
      have : j ∈ (Finset.range (q.natDegree + 1)).filter U :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hjd), hcon.1, hcon.2⟩
      exact absurd (Finset.le_max' _ j this) (not_le.2 hj)
    · exact Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hjd))
  -- the Newton element `α = c_{k+1} x + c_{k+2} x² + ⋯`
  set α := x * aeval x (divX^[k+1] f) with hαdef
  have hek : aeval x (divX^[k] f) = algebraMap W L (f.coeff k) + α :=
    aeval_divX_iterate_succ f x k
  have hαint : IsIntegral W α := by
    have : α = aeval x (divX^[k] f) - algebraMap W L (f.coeff k) := by rw [hek]; ring
    rw [this]
    exact (isIntegral_aeval_divX_iterate f x hfx hn k).sub isIntegral_algebraMap
  have hαV : α ∈ V.nonunits := by
    rw [V.mem_nonunits_iff, hαdef, map_mul, aeval_eq_sum_range]
    refine (mul_le_of_le_one_left' hvx).trans_lt ?_
    refine Valuation.map_sum_lt _ one_ne_zero fun m _ => ?_
    rw [Algebra.smul_def, map_mul, coeff_divX_iterate, hcoeff]
    have hm : algebraMap E L (q.coeff (m + (k + 1))) ∈ V.nonunits :=
      (algebraMap_mem_nonunits_iff V _).2 (hbig _ (by omega))
    rw [V.mem_nonunits_iff] at hm
    exact (mul_le_of_le_one_right' (by rw [map_pow]; exact pow_le_one' hvx _)).trans_lt hm
  have hαV' : V'.valuation α < 1 := (V'.mem_nonunits_iff).1 ((hc α hαint).1 hαV)
  -- `c_k` is a unit of `V'`
  have hck : V'.valuation (algebraMap W L (f.coeff k)) = 1 := by
    rw [hcoeff]
    have hmem : algebraMap E L (q.coeff k) ∈ V' := by
      rw [← ValuationSubring.mem_comap, ← h]; exact hq k
    have hnot : algebraMap E L (q.coeff k) ∉ V'.nonunits := by
      rw [algebraMap_mem_nonunits_iff, ← h]
      rintro (h0 | h0)
      · exact hkU.1 h0
      · exact h0 hkU.2
    rw [V'.mem_nonunits_iff, not_lt] at hnot
    exact le_antisymm ((V'.valuation_le_one_iff _).2 hmem) hnot
  have hvek : V'.valuation (aeval x (divX^[k] f)) = 1 := by
    rw [hek, Valuation.map_add_eq_of_lt_left _ (by rw [hck]; exact hαV'), hck]
  have hrel := pow_mul_aeval_divX_iterate f x hfx k
  have hlhs : V'.valuation (x ^ k * aeval x (divX^[k] f)) = V'.valuation x ^ k := by
    rw [map_mul, hvek, mul_one, map_pow]
  have hrhs : V'.valuation (-∑ i ∈ Finset.range k, algebraMap W L (f.coeff i) * x ^ i) <
      V'.valuation x ^ k := by
    rw [Valuation.map_neg]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hv'x)))
      fun i hi => ?_
    rw [map_mul, map_pow]
    have hci : V'.valuation (algebraMap W L (f.coeff i)) ≤ 1 := by
      rw [hcoeff, V'.valuation_le_one_iff, ← ValuationSubring.mem_comap, ← h]; exact hq i
    exact (mul_le_of_le_one_left' hci).trans_lt
      (pow_lt_pow_right₀ hv'x (Finset.mem_range.1 hi))
  rw [← hrel, hlhs] at hrhs
  exact lt_irrefl _ hrhs

end Center

section Conjugacy

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]

/-- An element integral over the restriction of a valuation subring lies in it. -/
theorem mem_of_isIntegral_comap (V : ValuationSubring Ω) {b : Ω}
    (hb : IsIntegral (V.comap (algebraMap E Ω)) b) : b ∈ V := by
  set W := V.comap (algebraMap E Ω)
  let φ : W →+* V :=
    { toFun := fun w => ⟨algebraMap E Ω w, w.2⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  letI : Algebra W V := φ.toAlgebra
  haveI : IsScalarTower W V Ω := IsScalarTower.of_algebraMap_eq fun w => by
    change algebraMap W Ω w = ((φ w : V) : Ω)
    rw [IsScalarTower.algebraMap_apply W E Ω]
    rfl
  have hV : IsIntegral V b := hb.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hV
  exact y.2

/-- **Conjugacy of extensions of a valuation.** In a (possibly infinite) Galois extension `Ω / E`,
two valuation subrings of `Ω` with the same restriction to `E` are conjugate under `Gal(Ω / E)`.
-/
theorem exists_algEquiv_mem_iff [IsGalois E Ω] (V₁ V₂ : ValuationSubring Ω)
    (h : V₁.comap (algebraMap E Ω) = V₂.comap (algebraMap E Ω)) :
    ∃ τ : Ω ≃ₐ[E] Ω, ∀ x, τ x ∈ V₂ ↔ x ∈ V₁ := by
  classical
  set W := V₁.comap (algebraMap E Ω) with hWdef
  let G := Ω ≃ₐ[E] Ω
  haveI : SMulCommClass G W Ω := ⟨fun g w x => by
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply W E Ω]
    change g (algebraMap E Ω _ * x) = algebraMap E Ω _ * g x
    rw [map_mul, AlgEquiv.commutes]⟩
  let B := integralClosure W Ω
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul G B := by
    refine ⟨continuous_prod_of_discrete_right.2 fun b => ?_⟩
    refine continuous_discrete_rng.2 fun c => isOpen_iff_forall_mem_open.2 fun g hg => ?_
    refine ⟨(g * ·) '' (MulAction.stabilizer G (b : Ω) : Set G), ?_,
      (isOpenMap_mul_left g) _ (stabilizer_isOpen_of_isIntegral (b : Ω)), ⟨1, one_mem _, mul_one g⟩⟩
    rintro _ ⟨s, hs, rfl⟩
    change (g * s) • b = c
    have hsb : s • b = b := Subtype.ext hs
    rw [mul_smul, hsb]
    exact hg
  haveI : Algebra.IsInvariant W B G := ⟨fun b hb => by
    have hfix : ∀ f : G, f (b : Ω) = b := fun f => congrArg Subtype.val (hb f)
    obtain ⟨e, he⟩ :=
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (b : Ω)).2 hfix)
    have hbi : IsIntegral W (b : Ω) := b.2
    rw [← he] at hbi
    have hbi' : IsIntegral W e :=
      (isIntegral_algebraMap_iff (algebraMap E Ω).injective).1 hbi
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hbi'
    refine ⟨y, Subtype.ext ?_⟩
    change algebraMap W Ω y = (b : Ω)
    rw [IsScalarTower.algebraMap_apply W E Ω, hy, he]⟩
  have hint₂ : ∀ b : B, (b : Ω) ∈ V₂ := fun b =>
    mem_of_isIntegral_comap V₂ (by rw [← h]; exact b.2)
  let φ₁ : B →+* V₁ :=
    { toFun := fun b => ⟨b, mem_of_isIntegral_comap V₁ b.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ₂ : B →+* V₂ :=
    { toFun := fun b => ⟨b, hint₂ b⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let P₁ : Ideal B := (IsLocalRing.maximalIdeal V₁).comap φ₁
  let P₂ : Ideal B := (IsLocalRing.maximalIdeal V₂).comap φ₂
  have hP₁ : ∀ b : B, b ∈ P₁ ↔ (b : Ω) ∈ V₁.nonunits := fun b =>
    (V₁.coe_mem_nonunits_iff (a := φ₁ b)).symm
  have hP₂ : ∀ b : B, b ∈ P₂ ↔ (b : Ω) ∈ V₂.nonunits := fun b =>
    (V₂.coe_mem_nonunits_iff (a := φ₂ b)).symm
  have hunder : P₁.under W = P₂.under W := by
    ext w
    change algebraMap W B w ∈ P₁ ↔ algebraMap W B w ∈ P₂
    rw [hP₁, hP₂]
    change algebraMap W Ω w ∈ _ ↔ algebraMap W Ω w ∈ _
    rw [IsScalarTower.algebraMap_apply W E Ω, algebraMap_mem_nonunits_iff,
      algebraMap_mem_nonunits_iff, ← h]
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := G) P₁ P₂ hunder
  -- the transported valuation subring
  let V₃ : ValuationSubring Ω := V₁.comap (τ.symm : Ω →+* Ω)
  have hV₃ : ∀ x, x ∈ V₃ ↔ τ.symm x ∈ V₁ := fun x => Iff.rfl
  have hV₃n : ∀ x, x ∈ V₃.nonunits ↔ τ.symm x ∈ V₁.nonunits := by
    intro x
    rw [V₃.mem_nonunits_iff_or, V₁.mem_nonunits_iff_or, hV₃, map_inv₀,
      map_eq_zero_iff _ τ.symm.injective]
  have hW₃ : V₃.comap (algebraMap E Ω) = W := by
    ext e
    rw [ValuationSubring.mem_comap, hV₃, AlgEquiv.commutes, ← ValuationSubring.mem_comap]
  have hcen : ∀ b : Ω, IsIntegral W b → (b ∈ V₃.nonunits ↔ b ∈ V₂.nonunits) := by
    intro b hb
    let bB : B := ⟨b, hb⟩
    have h2 : b ∈ V₂.nonunits ↔ τ⁻¹ • bB ∈ P₁ := by
      rw [← hP₂ bB, hτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [h2, hP₁, hV₃n]
    rfl
  have hle₁ : V₃ ≤ V₂ := le_of_center V₃ V₂ (by rw [hW₃, h]) (by
    intro b hb; rw [hW₃] at hb; exact hcen b hb)
  have hle₂ : V₂ ≤ V₃ := le_of_center V₂ V₃ (by rw [hW₃, h]) (by
    intro b hb; rw [← h] at hb; exact (hcen b hb).symm)
  refine ⟨τ, fun x => ?_⟩
  have : τ x ∈ V₃ ↔ x ∈ V₁ := by rw [hV₃, AlgEquiv.symm_apply_apply]
  rw [← this]
  exact ⟨fun hx => hle₂ hx, fun hx => hle₁ hx⟩

end Conjugacy

section Relative

variable {P Ω : Type*} [Field P] [Field Ω] [Algebra P Ω]

/-- An algebraically closed field of characteristic zero is Galois over every subfield over
which it is algebraic. -/
theorem isGalois_of_isAlgClosed [IsAlgClosed Ω] [CharZero Ω] (E : IntermediateField P Ω)
    [Algebra.IsAlgebraic E Ω] : IsGalois E Ω := by
  haveI : CharZero E := (algebraMap E Ω).charZero
  haveI : Algebra.IsSeparable E Ω := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Normal E Ω :=
    normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  exact ⟨⟩

/-- **Correcting an automorphism to preserve a valuation.** Let `E` be an intermediate field of
`Ω / P` with `Ω / E` Galois and `s₀ ∈ Aut(Ω / P)` preserving the valuation subring `V` on the
elements of `E`.  Then some `τ ∈ Aut(Ω / P)` fixing `E` pointwise makes `s₀ ∘ τ` preserve `V`. -/
theorem exists_fixing_comp_mem_iff (E : IntermediateField P Ω) [IsGalois E Ω]
    (V : ValuationSubring Ω) (s₀ : Ω ≃ₐ[P] Ω) (hs : ∀ x ∈ E, s₀ x ∈ V ↔ x ∈ V) :
    ∃ τ : Ω ≃ₐ[P] Ω, (∀ x ∈ E, τ x = x) ∧ ∀ x, s₀ (τ x) ∈ V ↔ x ∈ V := by
  let V' : ValuationSubring Ω := V.comap s₀.toRingEquiv.toRingHom
  have hV' : ∀ x, x ∈ V' ↔ s₀ x ∈ V := fun x => Iff.rfl
  have h : V.comap (algebraMap E Ω) = V'.comap (algebraMap E Ω) := by
    ext e
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hV']
    exact (hs _ e.2).symm
  obtain ⟨τ, hτ⟩ := exists_algEquiv_mem_iff V V' h
  refine ⟨τ.restrictScalars P, fun x hx => τ.commutes ⟨x, hx⟩, fun x => ?_⟩
  exact hτ x

end Relative

end Iut.SourceFaithful.ValuationConjugacy

#print axioms Iut.SourceFaithful.ValuationConjugacy.le_of_center
#print axioms Iut.SourceFaithful.ValuationConjugacy.exists_algEquiv_mem_iff
#print axioms Iut.SourceFaithful.ValuationConjugacy.exists_fixing_comp_mem_iff
