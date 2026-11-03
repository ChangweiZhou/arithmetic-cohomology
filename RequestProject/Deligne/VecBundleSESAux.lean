import RequestProject.Deligne.ComplexSES
import RequestProject.Deligne.Lemma48

/-!
# Short exact sequences of two-term complexes: exterior-algebra tools (§9 inputs, B3a)

Tools for the naturality of `detSES` (`VecBundleSESNat`):
* `CxSES dA dB dC`: a termwise short exact sequence `0 → A → B → C → 0` of two-term complexes.
* `ShortExact.prodMap`: products of short exact sequences.
* `eaMap_absorb`: the vanishing argument (`wedge_map_indep`) in the exterior algebra.
* `detMulEquiv_ea`, `pushQ_ea`: `detMulEquiv` and `pushQ` evaluated in the exterior algebra.
* **`exists_adapted_section`**: for a map of short exact sequences of two-term complexes that
  is termwise a quasi-isomorphism, a section of the middle cone map adapted to the sequences.

General: any commutative ring.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-- **A termwise short exact sequence of two-term complexes** `0 → A → B → C → 0`. -/
structure CxSES {A0 A1 B0 B1 C0 C1 : Type*} [AddCommGroup A0] [Module R A0] [AddCommGroup A1]
    [Module R A1] [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (dA : A0 →ₗ[R] A1) (dB : B0 →ₗ[R] B1) (dC : C0 →ₗ[R] C1) where
  i0 : A0 →ₗ[R] B0
  π0 : B0 →ₗ[R] C0
  i1 : A1 →ₗ[R] B1
  π1 : B1 →ₗ[R] C1
  h0 : ShortExact i0 π0
  h1 : ShortExact i1 π1
  ci : dB ∘ₗ i0 = i1 ∘ₗ dA
  cπ : dC ∘ₗ π0 = π1 ∘ₗ dB

section Prod

variable {A B C A' B' C' : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C']

/-- Products of short exact sequences are short exact. -/
theorem ShortExact.prodMap {i : A →ₗ[R] B} {π : B →ₗ[R] C} {i' : A' →ₗ[R] B'}
    {π' : B' →ₗ[R] C'} (h : ShortExact i π) (h' : ShortExact i' π') :
    ShortExact (i.prodMap i') (π.prodMap π') where
  inj x y hxy := Prod.ext (h.inj (congrArg Prod.fst hxy)) (h'.inj (congrArg Prod.snd hxy))
  exact y := by
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := (h.exact y.1).mp (congrArg Prod.fst hy)
      obtain ⟨a', ha'⟩ := (h'.exact y.2).mp (congrArg Prod.snd hy)
      exact ⟨(a, a'), Prod.ext ha ha'⟩
    · rintro ⟨x, rfl⟩
      exact Prod.ext (h.exact.apply_apply_eq_zero x.1) (h'.exact.apply_apply_eq_zero x.2)
  surj y := by
    obtain ⟨b, hb⟩ := h.surj y.1
    obtain ⟨b', hb'⟩ := h'.surj y.2
    exact ⟨(b, b'), Prod.ext hb hb'⟩

end Prod

section EA

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- **The vanishing argument in the exterior algebra**: if `g, g'` differ by values in `i(A)`,
then `(⋀i)α · (⋀g')γ = (⋀i)α · (⋀g)γ` for `α` of top degree. -/
theorem eaMap_absorb [Module.Finite R A] [Module.Projective R A] {a c : ℕ}
    (hA : HasRank (R := R) A a) (i : A →ₗ[R] B) (g g' : C →ₗ[R] B)
    (hg : ∀ v, ∃ t, g' v = g v + i t) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    ExteriorAlgebra.map i (α : ExteriorAlgebra R A) * ExteriorAlgebra.map g' (γ : ExteriorAlgebra R C) =
      ExteriorAlgebra.map i (α : ExteriorAlgebra R A) * ExteriorAlgebra.map g (γ : ExteriorAlgebra R C) := by
  have := congrArg Subtype.val (wedge_map_indep i hA g g' hg α γ)
  rwa [wedge_coe, wedge_coe, coe_map, coe_map, coe_map] at this

/-- `detMulEquiv` in the exterior algebra, computed with any section. -/
theorem detMulEquiv_ea [Module.Finite R A] [Module.Projective R A] [Module.Finite R C]
    [Module.Projective R C] {i : A →ₗ[R] B} {π : B →ₗ[R] C} {a c : ℕ} (h : ShortExact i π)
    (hA : HasRank (R := R) A a) (hC : HasRank (R := R) C c) (s : C →ₗ[R] B)
    (hs : π ∘ₗ s = LinearMap.id) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    ((detMulEquiv h hA hC (α ⊗ₜ γ) : ⋀[R]^(a + c) B) : ExteriorAlgebra R B) =
      ExteriorAlgebra.map i (α : ExteriorAlgebra R A) * ExteriorAlgebra.map s (γ : ExteriorAlgebra R C) := by
  rw [detMulEquiv_apply_eq h hA hC s hs, detMul_tmul, wedge_coe, coe_map, coe_map]

end EA

section Push

variable {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {p0 p1 q0 q1 : ℕ} {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}
  [Nontrivial R]

/-- **`pushQ` in the exterior algebra of `P¹ × Q⁰`**, for any section `σ` of the cone map. -/
theorem pushQ_ea (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (σ : Q1 →ₗ[R] P1 × Q0) (hσ : coneOut d' f1 ∘ₗ σ = LinearMap.id)
    (φ : detCx (R := R) P0 P1 p0 p1) (γ : ⋀[R]^p1 P1) (β : ⋀[R]^q1 Q1) :
    ExteriorAlgebra.map (LinearMap.inl R P1 Q0) (γ : ExteriorAlgebra R P1) *
        ExteriorAlgebra.map (LinearMap.inr R P1 Q0)
          ((pushQ hq hP0 hP1 hQ0 hQ1 φ β : ⋀[R]^q0 Q0) : ExteriorAlgebra R Q0) =
      ExteriorAlgebra.map σ (β : ExteriorAlgebra R Q1) *
        ExteriorAlgebra.map (coneIn d f0) ((φ γ : ⋀[R]^p0 P0) : ExteriorAlgebra R P0) := by
  have h := congrArg (fun x => ((μsplit hP1 hQ0 x : ⋀[R]^(p1 + q0) (P1 × Q0)) :
    ExteriorAlgebra R (P1 × Q0))) (pushQ_spec hq hP0 hP1 hQ0 hQ1 φ γ β)
  simp only at h
  rw [μsplit_coe, conePhi_spec hq hP0 hP1 hQ0 hQ1 σ hσ, coe_map, coe_map, coe_map, coe_map] at h
  exact h

end Push

section Adapted

variable {P'1 P1 P''1 Q'0 Q0 Q''0 Q'1 Q1 Q''1 : Type*}
  [AddCommGroup P'1] [Module R P'1] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P''1] [Module R P''1] [AddCommGroup Q'0] [Module R Q'0]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q''0] [Module R Q''0]
  [AddCommGroup Q'1] [Module R Q'1] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup Q''1] [Module R Q''1]
  {jP1 : P'1 →ₗ[R] P1} {qP1 : P1 →ₗ[R] P''1} {jQ0 : Q'0 →ₗ[R] Q0} {qQ0 : Q0 →ₗ[R] Q''0}
  {jQ1 : Q'1 →ₗ[R] Q1} {qQ1 : Q1 →ₗ[R] Q''1}
  {f'1 : P'1 →ₗ[R] Q'1} {f1 : P1 →ₗ[R] Q1} {f''1 : P''1 →ₗ[R] Q''1}
  {dQ' : Q'0 →ₗ[R] Q'1} {dQ : Q0 →ₗ[R] Q1} {dQ'' : Q''0 →ₗ[R] Q''1}

/-- **An adapted section of the middle cone map.** For a map of short exact sequences, with
sections `σ'`, `σ''` of the outer cone maps and sections `s` of the projections, the middle cone
map has a section `σ` extending `σ'` on `Q'¹` and agreeing with `s ∘ σ''` on `s(Q''¹)` up to
the image of `P'¹ × Q'⁰`. -/
theorem exists_adapted_section (hQ1 : ShortExact jQ1 qQ1)
    (sP1 : P''1 →ₗ[R] P1) (hsP1 : qP1 ∘ₗ sP1 = LinearMap.id)
    (sQ0 : Q''0 →ₗ[R] Q0) (hsQ0 : qQ0 ∘ₗ sQ0 = LinearMap.id)
    (sQ1 : Q''1 →ₗ[R] Q1) (hsQ1 : qQ1 ∘ₗ sQ1 = LinearMap.id)
    (σ' : Q'1 →ₗ[R] P'1 × Q'0) (hσ' : coneOut dQ' f'1 ∘ₗ σ' = LinearMap.id)
    (σ'' : Q''1 →ₗ[R] P''1 × Q''0) (hσ'' : coneOut dQ'' f''1 ∘ₗ σ'' = LinearMap.id)
    (c1 : f1 ∘ₗ jP1 = jQ1 ∘ₗ f'1) (c2 : dQ ∘ₗ jQ0 = jQ1 ∘ₗ dQ')
    (c3 : qQ1 ∘ₗ f1 = f''1 ∘ₗ qP1) (c4 : qQ1 ∘ₗ dQ = dQ'' ∘ₗ qQ0) :
    ∃ σ : Q1 →ₗ[R] P1 × Q0, coneOut dQ f1 ∘ₗ σ = LinearMap.id ∧
      σ ∘ₗ jQ1 = jP1.prodMap jQ0 ∘ₗ σ' ∧
      ∀ y, ∃ t, σ (sQ1 y) = sP1.prodMap sQ0 (σ'' y) + jP1.prodMap jQ0 t := by
  set r := retr hQ1 sQ1 hsQ1
  have hr : ∀ x, jQ1 (r x) = x - sQ1 (qQ1 x) := retr_spec hQ1 sQ1 hsQ1
  have hsQ1' : ∀ y, qQ1 (sQ1 y) = y := fun y => LinearMap.congr_fun hsQ1 y
  have hrj : ∀ y, r (jQ1 y) = y := fun y => hQ1.inj (by
    rw [hr, hQ1.exact.apply_apply_eq_zero, map_zero, sub_zero])
  have hrs : ∀ y, r (sQ1 y) = 0 := fun y => hQ1.inj (by rw [hr, hsQ1', sub_self, map_zero])
  set J := jP1.prodMap jQ0
  set K := coneOut dQ f1
  set w := sP1.prodMap sQ0 ∘ₗ σ''
  have hKJ : ∀ z, K (J z) = jQ1 (coneOut dQ' f'1 z) := fun z => by
    have e1 := LinearMap.congr_fun c1 z.1
    have e2 := LinearMap.congr_fun c2 z.2
    simp only [LinearMap.comp_apply] at e1 e2
    simp [K, J, e1, e2]
  have hKσ' : ∀ y, K (J (σ' y)) = jQ1 y := fun y => by
    rw [hKJ]; exact congrArg jQ1 (LinearMap.congr_fun hσ' y)
  have hqKw : ∀ y, qQ1 (K (w y)) = y := fun y => by
    have e1 := LinearMap.congr_fun c3 (sP1 (σ'' y).1)
    have e2 := LinearMap.congr_fun c4 (sQ0 (σ'' y).2)
    have e3 := LinearMap.congr_fun hsP1 (σ'' y).1
    have e4 := LinearMap.congr_fun hsQ0 (σ'' y).2
    have e5 := LinearMap.congr_fun hσ'' y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at e1 e2 e3 e4 e5
    simp only [K, w, LinearMap.comp_apply, LinearMap.prodMap_apply, coneOut_apply, map_sub, e1, e2,
      e3, e4]
    simpa using e5
  refine ⟨J ∘ₗ σ' ∘ₗ r + (w - J ∘ₗ σ' ∘ₗ r ∘ₗ K ∘ₗ w) ∘ₗ qQ1, ?_, ?_, fun y => ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub,
      hKσ', hr, hqKw, LinearMap.id_apply]
    abel
  · refine LinearMap.ext fun y => ?_
    simp [hrj, hQ1.exact.apply_apply_eq_zero]
  · refine ⟨-(σ' (r (K (w y)))), ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, hrs, hsQ1',
      map_zero, map_neg, zero_add, w]
    abel

end Adapted

end ArithCoh.Deligne
