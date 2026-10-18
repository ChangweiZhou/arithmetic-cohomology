import RequestProject.Archimedean.ComplexFibreOriginalSymmetricInvariantQuadratic
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricChartGeometry
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricChartAffineInvariants
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Original involution quotient: exact prime-fibre orbit classification

We work backward from the still-missing nonaffine categorical quotient of
the actual ordered point parameter B=X_C×X_C. The first NEW geometric
obligation after finite surjective q and topological open descent is to prove
that a prime of an original invariant affine coordinate ring has no hidden
points in its fibre beyond a single orbit of the actual original swap.

Here this is proved for ANY involution of an arbitrary commutative algebra.
Let S=A^τ. Suppose primes P,Q of A contract to the SAME prime of S.
For each x in P, the fixed norm x*τ(x) lies in the contraction and thus in Q.
Primality of Q yields x∈Q or τ(x)∈Q. Therefore P is contained in the UNION
of the two ideals Q and τ^-1 Q. The pinned Ideal.subset_union implies P is
contained in one of them. INCOMPARABILITY for the integral extension
S⊆A turns that inclusion into equality, giving exactly the two-point orbit.

Crucially, this handles ALL prime ideals, not only closed complex-valued
points; it does not assume 2 is invertible or A is a domain. We specialize the
same theorem to the genuine original curve affine ordered-pair coordinate
algebra and its actual factor-exchange automorphism.

The global quotient orbit claim still needs transport through the real
scheme chart cartesian squares and quotient-colimit identifications.
Source-only U candidate. No Lean, Lake, CI, kernel or axiom check was run.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

universe u v

/-- INCOMPARABILITY for primes of an integral algebra, in the precise
form needed for fixed-ring quotient fibres: a prime inclusion P⊆Q with
equal contractions is equality. The contradiction uses the pinned
integral-element coefficient lemma, not a generic quotient assumption. -/
theorem originalIntegralPrime_eq_of_le_sameContraction
    {R : Type*} {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A]
    (P Q : Ideal A) [P.IsPrime]
    (hPQ : P ≤ Q)
    (hcon : P.comap (algebraMap R A) =
      Q.comap (algebraMap R A)) : P = Q := by
  by_contra hne
  have hlt : P < Q := lt_of_le_of_ne hPQ hne
  obtain ⟨_, x, hxQ, hxP⟩ := SetLike.lt_iff_le_and_exists.mp hlt
  have hstrict : P.comap (algebraMap R A) <
      Q.comap (algebraMap R A) :=
    Ideal.comap_lt_comap_of_integral_mem_sdiff hPQ
      ⟨hxQ, hxP⟩ (Algebra.IsIntegral.isIntegral x)
  exact (ne_of_lt hstrict) hcon

/-- TWO-ORBIT theorem for the full prime spectrum of any involution
fixed ring S=A^τ. If prime P and prime Q have the same S-contraction,
then P=Q or P=τ⁻¹(Q) as IDEALS, including generic and nonclosed points.
The proof genuinely uses integrality and incomparability. -/
theorem originalInvolutiveFixedSubalgebra_primeFibre_orbit
    {k : Type u} {A : Type v}
    [CommRing k] [CommRing A] [Algebra k A]
    (τ : A ≃ₐ[k] A) (hτ : ∀ x : A, τ (τ x) = x)
    (P Q : Ideal A) [P.IsPrime] [Q.IsPrime]
    (hcon :
      P.comap
        (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom =
      Q.comap
        (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom) :
    P = Q ∨ P = Q.comap τ.toRingHom := by
  let S := originalInvolutiveFixedSubalgebra τ
  letI : Algebra S A := inferInstance
  letI : Algebra.IsIntegral S A :=
    originalInvolutiveFixedSubalgebra_isIntegral τ hτ
  have hcon' : P.comap (algebraMap S A) =
      Q.comap (algebraMap S A) := hcon
  have horbit : (P : Set A) ⊆
      (Q : Set A) ∪ ((Q.comap τ.toRingHom) : Set A) := by
    intro x hxP
    let n : S := originalInvolutiveNorm τ hτ x
    have hnP : (n : A) ∈ P := by
      change x * τ x ∈ P
      exact P.mul_mem_right (τ x) hxP
    have hnPcon : n ∈ P.comap (algebraMap S A) := hnP
    have hnQcon : n ∈ Q.comap (algebraMap S A) :=
      hcon' ▸ hnPcon
    have hnQ : x * τ x ∈ Q := hnQcon
    rcases (inferInstanceAs Q.IsPrime).mem_or_mem hnQ with hxQ | hτxQ
    · exact Or.inl hxQ
    · exact Or.inr hτxQ
  rcases Ideal.subset_union.mp horbit with hPQ | hPQt
  · exact Or.inl
      (originalIntegralPrime_eq_of_le_sameContraction
        (R := S) P Q hPQ hcon')
  · right
    have hfixed : (Q.comap τ.toRingHom).comap (algebraMap S A) =
        Q.comap (algebraMap S A) := by
      apply Ideal.ext
      intro s
      change τ (s : A) ∈ Q ↔ (s : A) ∈ Q
      rw [s.property]
    exact originalIntegralPrime_eq_of_le_sameContraction
      (R := S) P (Q.comap τ.toRingHom) hPQt
      (hcon'.trans hfixed.symm)

/-- The same algebraic fibre-orbit theorem stated on actual PRIME SPECTRUM
POINTS. In particular, no density argument via complex closed points is
needed for quotient-chart saturation. -/
theorem originalInvolutiveFixedSubalgebra_primeSpectrum_fibre_orbit
    {k : Type u} {A : Type v}
    [CommRing k] [CommRing A] [Algebra k A]
    (τ : A ≃ₐ[k] A) (hτ : ∀ x : A, τ (τ x) = x)
    (p q : PrimeSpectrum A)
    (hcon :
      PrimeSpectrum.comap
        (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom p =
      PrimeSpectrum.comap
        (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom q) :
    p = q ∨ p = PrimeSpectrum.comap τ.toRingHom q := by
  have hcon' : p.asIdeal.comap
      (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom =
      q.asIdeal.comap
      (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom :=
    congrArg PrimeSpectrum.asIdeal hcon
  rcases originalInvolutiveFixedSubalgebra_primeFibre_orbit
      τ hτ p.asIdeal q.asIdeal hcon' with h | h
  · exact Or.inl (PrimeSpectrum.ext h)
  · exact Or.inr (PrimeSpectrum.ext h)

/-- Concrete ORIGINAL-curve affine ring specialization of the foregoing
prime-orbit theorem. The ring and involution are literally Γ(U×U,O)
and its actual factor-swap, NOT the formal polynomial Sym² fixture. -/
theorem complexFibreOriginalSymmetricOrderedChart_primeFibre_orbit
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (U : (complexFibre C σ).affineOpens)
    (P Q : Ideal
      (complexFibreOriginalSymmetricOrderedChartRing C σ U))
    [P.IsPrime] [Q.IsPrime]
    (hcon :
      letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      P.comap (Subalgebra.val
        (originalInvolutiveFixedSubalgebra
          (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U))).toRingHom =
      Q.comap (Subalgebra.val
        (originalInvolutiveFixedSubalgebra
          (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U))).toRingHom) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    P = Q ∨ P = Q.comap
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U).toRingHom := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalInvolutiveFixedSubalgebra_primeFibre_orbit
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (complexFibreOriginalSymmetricOrderedChartRingSwap_involutive C σ U)
    P Q hcon

end ArithCoh.Archimedean
