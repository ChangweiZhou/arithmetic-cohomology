import RequestProject.Deligne.Noether.NodeODP

/-! # Node presentation from the two branches (N13 / semistability)

`node_localLength_of_odp`: for distinct height-one primes `P = (f)`, `Q = (h)` of a 2-dimensional
regular local domain containing `π`, with `A/(π)` an ordinary double point: `P + Q = 𝔪`,
`ℓ(A/(P+Q)) = 1`, `π = u f h` with `u` a unit.
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.Noether

variable {A : Type*} [CommRing A] [IsLocalRing A]

omit [IsLocalRing A] in
/-- Distinct height-one primes are incomparable. -/
theorem eq_of_le_of_height_eq_one [IsNoetherianRing A] {P Q : Ideal A} [P.IsPrime]
    (hPQ : P ≤ Q) (hP : P.height = 1) (hQ : Q.height = 1) : P = Q := by
  by_contra hne
  have := Ideal.height_strict_mono_of_is_prime (lt_of_le_of_ne hPQ hne)
  rw [hP, hQ] at this
  exact lt_irrefl _ this

omit [IsLocalRing A] in
/-- `π ∈ (f) ∩ (h)` with `(h)` prime and `f ∉ (h)` gives `π = u·f·h`. -/
theorem exists_mul_of_mem_two_primes {π f h : A} (hQ : (Ideal.span {h}).IsPrime)
    (hfQ : f ∉ Ideal.span {h}) (hπf : π ∈ Ideal.span {f}) :
    π ∈ Ideal.span {h} → ∃ u : A, π = u * f * h := by
  intro hπh
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hπf
  have ha : a ∈ Ideal.span {h} := (hQ.mem_or_mem hπh).resolve_right hfQ
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  exact ⟨u, by ring⟩

/-- **Local intersection number 1 at a rational node of a regular arithmetic surface.**
`A` a 2-dimensional regular local domain, `φ : A ↠ R` with `ker φ = (π)`, `R` an ordinary double
point; `P = (f)`, `Q = (h)` distinct height-one primes containing `π` (the two branches; on a
regular surface of dimension `≤ 2` height-one primes are principal). Then `P + Q = 𝔪`,
`ℓ(A/(P+Q)) = 1`, and `π = u·f·h` with `u` a unit: the node presentation `𝔪 = (f,h)`, `π = u f h`. -/
theorem node_localLength_of_odp [IsNoetherianRing A] [IsDomain A]
    (hreg : (maximalIdeal A).spanFinrank = 2) (hdim : ringKrullDim A = 2)
    {R : Type*} [CommRing R] [IsLocalRing R] (φ : A →+* R) (hφ : Function.Surjective φ)
    (π : A) (hker : RingHom.ker φ = Ideal.span {π}) (hodp : OrdinaryDoublePointLocal R)
    (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (hP : P.height = 1) (hQ : Q.height = 1)
    (hPQ : P ≠ Q) (hπP : π ∈ P) (hπQ : π ∈ Q) (f h : A) (hf : P = Ideal.span {f})
    (hh : Q = Ideal.span {h}) :
    P ⊔ Q = maximalIdeal A ∧ Module.length A (A ⧸ (P ⊔ Q)) = 1 ∧
      ∃ u : A, IsUnit u ∧ π = u * f * h := by
  have hfQ : f ∉ Ideal.span {h} := by
    intro hfQ
    apply hPQ
    refine eq_of_le_of_height_eq_one ?_ hP hQ
    rw [hf, hh, Ideal.span_singleton_le_iff_mem]; exact hfQ
  have hQp : (Ideal.span {h}).IsPrime := hh ▸ inferInstance
  obtain ⟨u, hu⟩ := exists_mul_of_mem_two_primes hQp hfQ (hf ▸ hπP) (hh ▸ hπQ)
  have hfm : f ∈ maximalIdeal A :=
    le_maximalIdeal (Ideal.IsPrime.ne_top ‹P.IsPrime›) (hf ▸ Ideal.mem_span_singleton_self f)
  have hhm : h ∈ maximalIdeal A :=
    le_maximalIdeal (Ideal.IsPrime.ne_top ‹Q.IsPrime›) (hh ▸ Ideal.mem_span_singleton_self h)
  obtain ⟨hunit, hm, hlen⟩ := node_presentation_of_odp hreg hdim φ hφ π hker hodp u f h hu hfm hhm
  refine ⟨?_, ?_, u, hunit, hu⟩
  · rw [hf, hh, ← Ideal.span_insert, hm]
  · rw [hf, hh]; exact hlen


end ArithCoh.Deligne.Noether
