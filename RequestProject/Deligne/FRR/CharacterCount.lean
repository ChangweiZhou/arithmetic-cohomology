import Mathlib

/-! # FRR Z08, part 4: counting `K`-points over a finite extension

`card_le_of_agree_on_subalgebra`: if `A` is spanned over a subalgebra `S` by `δ` elements, a
finite family of distinct `K`-algebra maps `A → K` agreeing on `S` has at most `δ` members.
Proof: their value vectors on the spanning family are linearly independent in `K^δ`, by
Dedekind's independence of characters (`linearIndependent_monoidHom`).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Deligne.FRR

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- **Counting characters over a finite extension.** If `A` is spanned over a subalgebra `S` by
`δ` elements, then any finite family of distinct `K`-algebra maps `A → K` that agree on `S` has
at most `δ` members. -/
theorem card_le_of_agree_on_subalgebra (S : Subalgebra K A) {δ : ℕ} (e : Fin δ → A)
    (he : Submodule.span S (Set.range e) = ⊤) {ι : Type*} [Fintype ι]
    (χ : ι → (A →ₐ[K] K)) (hχ : Function.Injective χ) (ψ : A → K)
    (hagree : ∀ i, ∀ r ∈ S, χ i r = ψ r) : Fintype.card ι ≤ δ := by
  classical
  let v : ι → (Fin δ → K) := fun i j => χ i (e j)
  suffices hv : LinearIndependent K v by
    have h := hv.fintype_card_le_finrank
    rwa [Module.finrank_fin_fun] at h
  rw [Fintype.linearIndependent_iff]
  intro a ha
  -- the relation holds on every element of `A`
  have hall : ∀ z : A, ∑ i, a i * χ i z = 0 := by
    intro z
    have hz : z ∈ Submodule.span S (Set.range e) := by rw [he]; trivial
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have := congrFun ha j
      simpa [v, Finset.sum_apply] using this
    | zero => simp
    | add y z _ _ hy hz => simp [mul_add, Finset.sum_add_distrib, hy, hz]
    | smul r y _ hy =>
      have hr : ∀ i, χ i (r • y) = ψ r * χ i y := by
        intro i
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hagree i r r.2]
      simp only [hr]
      calc ∑ i, a i * (ψ r * χ i y) = ψ r * ∑ i, a i * χ i y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hy, mul_zero]
  have hli : LinearIndependent K (fun i => ((χ i : A →ₐ[K] K) : A →* K) : ι → A → K) := by
    have h0 := linearIndependent_monoidHom A K
    refine h0.comp (fun i => ((χ i : A →ₐ[K] K) : A →* K)) ?_
    intro i j hij
    apply hχ
    ext z
    exact congrArg (fun f : A →* K => f z) hij
  rw [Fintype.linearIndependent_iff] at hli
  refine hli a ?_
  funext z
  simpa [Finset.sum_apply, smul_eq_mul] using hall z

end ArithCoh.Deligne.FRR
