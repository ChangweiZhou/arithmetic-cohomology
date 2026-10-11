import RequestProject.Faltings.Calculus.ForwardOriginalFibreAffinePresentation
import RequestProject.Faltings.Calculus.ForwardVerticalTensorKernel
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Faltings 1984 forward §2: the FULL AFFINE-LOCALIZED vertical kernel equation

Previously:
  1. the actual original horizontal scheme E.D had been proven affine,
     with finite coordinate ring B=Γ(E.D,⊤) over O_K;
  2. Mathlib's quotIdealMapEquivTensorQuot derived the exact
     global affine vertical kernel
       ker(B -> B ⊗[R] (R/I)) = I B;
  3. W_v=(E→Spec O_K).fiber(v) was identified by a
     CANONICAL original scheme isomorphism with
       Spec(B ⊗[O_K] κ(v)).

The next local algebra theorem should NOT assume any desired
surface-stalk kernel or intersection-multiplicity identity.

Mathlib already contains
  IsLocalization.ker_map:
    ker(localized surjective map) = localization(ker(original map))
whenever the image of the inverted multiplicative subset is
the corresponding subset in the target.

This file instantiates that theorem for a SURJECTIVE ring map
f:B→T at an arbitrary prime q of T. It proves from hf and
the definition of p=f⁻¹(q) that
  Submonoid.map f p.primeCompl = q.primeCompl.
It then derives, WITHOUT new kernel-equality hypotheses,

  ker(B_p -> T_q) = (ker f) B_p.

The canonical tensor-fibre map
  f_I:B→B⊗[R](R/I), b↦b⊗1,
is PROVED surjective via the existing quotient-tensor equivalence.
Therefore at every q of the TRUE affine fibre the localized
kernel is EXACTLY the extension of I·B:

  ker(B_{f_I^{-1}(q)} -> (B⊗_R R/I)_q)
       = (I B)·B_{f_I^{-1}(q)}.

This is the FULL affine-local kernel statement, not merely one
containment, and the proof is original Mathlib commutative algebra.

It does not yet identify the localized map with the specific
`Scheme.Hom.stalkMap` of the original fibre immersion;
that is the remaining diagram compatibility to discharge
`originalHorizontalVertical_kernelBaseChangeCondition` on X.
The already constructed W_v≅Spec(T_v) and the PINNED
`Scheme.localRingHom_comp_stalkIso` are the exact geometric tools.
No numeric intersection, self-Green metric, RR or Noether
identity appears as an input.

Source-only WIP until pinned lean/kernel audit succeeds.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

/-- Any SURJECTIVE map f:B→T has exactly the expected localized
kernel at every true target prime q. This is derived from
IsLocalization.ker_map, not assumed as a localization theorem
for a synthetic arithmetic intersection structure. -/
theorem originalSurjectiveAffine_localizedKernel
    {B T : Type*} [CommRing B] [CommRing T]
    (f : B →+* T) (hf : Function.Surjective f)
    (q : PrimeSpectrum T) :
    RingHom.ker (Localization.localRingHom
      (q.comap f).asIdeal q.asIdeal f rfl) =
      (RingHom.ker f).map
        (algebraMap B
          (Localization.AtPrime (q.comap f).asIdeal)) := by
  let p : PrimeSpectrum B := q.comap f
  have hM :
      Submonoid.map f p.asIdeal.primeCompl =
        q.asIdeal.primeCompl := by
    change Submonoid.map f (q.asIdeal.comap f).primeCompl =
      q.asIdeal.primeCompl
    ext t
    constructor
    · rintro ⟨b, hb, rfl⟩
      simpa only [Ideal.mem_primeCompl_iff, Ideal.mem_comap] using hb
    · intro ht
      obtain ⟨b, rfl⟩ := hf t
      refine ⟨b, ?_, rfl⟩
      simpa only [Ideal.mem_primeCompl_iff, Ideal.mem_comap] using ht
  change RingHom.ker (Localization.localRingHom
    p.asIdeal q.asIdeal f rfl) =
    (RingHom.ker f).map (algebraMap B (Localization.AtPrime p.asIdeal))
  simpa only [Localization.localRingHom] using
    (IsLocalization.ker_map
      (S := Localization.AtPrime p.asIdeal)
      (Q := Localization.AtPrime q.asIdeal)
      (g := f) hM)

/-- The ACTUAL affine tensor base-change map B→B⊗[R](R/I)
is SURJECTIVE. The proof factors it through the already
constructed equivalence with the original quotient B/(IB);
surjectivity is not introduced as a hypothesis to the
localized-kernel theorem. -/
theorem originalAffineVerticalTensor_surjective
    (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal R) :
    Function.Surjective
      (Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := B) (B := R ⧸ I)) := by
  let J := I.map (algebraMap R B)
  let e : (B ⧸ J) ≃ₐ[B] (B ⊗[R] (R ⧸ I)) :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  have h :
      (Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := B) (B := R ⧸ I)) =
        e.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk J) := by
    ext b
    change (b ⊗ₜ[R] 1) = e (Ideal.Quotient.mk J b)
    exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk B I b).symm
  rw [h]
  exact e.surjective.comp Ideal.Quotient.mk_surjective

/-- FULL LOCAL KERNEL of the original affine vertical tensor
map at every point q of the true fibre Spec(B⊗_R R/I).
No hKernel, hLength or Krull-dimension hypothesis. -/
theorem originalAffineVerticalTensor_localizedKernel
    (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal R)
    (q : PrimeSpectrum (B ⊗[R] (R ⧸ I))) :
    let f : B →+* B ⊗[R] (R ⧸ I) :=
      Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := B) (B := R ⧸ I)
    RingHom.ker
      (Localization.localRingHom (q.comap f).asIdeal q.asIdeal f rfl) =
      (I.map (algebraMap R B)).map
        (algebraMap B
          (Localization.AtPrime (q.comap f).asIdeal)) := by
  let f : B →+* B ⊗[R] (R ⧸ I) :=
    Algebra.TensorProduct.includeLeftRingHom
      (R := R) (A := B) (B := R ⧸ I)
  dsimp only
  calc
    RingHom.ker
      (Localization.localRingHom (q.comap f).asIdeal q.asIdeal f rfl) =
        (RingHom.ker f).map
          (algebraMap B
            (Localization.AtPrime (q.comap f).asIdeal)) :=
      originalSurjectiveAffine_localizedKernel f
        (originalAffineVerticalTensor_surjective R B I) q
    _ = (I.map (algebraMap R B)).map
          (algebraMap B
            (Localization.AtPrime (q.comap f).asIdeal)) := by
      rw [originalAffineVerticalTensor_ker R B I]

end ArithCoh.Faltings.Calculus
