module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Point detection for smooth algebras

Smoothness over a field implies reducedness, proved through actual standard
étale local presentations. A flat unramified algebra over a domain injects
into its generic fibre, which is reduced. The Nullstellensatz then proves
that field-valued points detect elements of a smooth finite type algebra
over an algebraically closed field.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace ArithCoh.Archimedean

/-- A flat, essentially finite type, formally unramified algebra over a
domain is reduced: its generic fibre is reduced and flatness makes the
generic-fibre inclusion injective. -/
theorem isReduced_of_flat_unramified_domain
    (R A : Type*) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [Algebra.FormallyUnramified R A]
    [Algebra.EssFiniteType R A] : IsReduced A := by
  let F := FractionRing R
  letI : IsReduced (F ⊗[R] A) :=
    Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[R] A)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : A →ₐ[R] F ⊗[R] A)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R F))

/-- Every smooth algebra over a field is reduced. No reducedness hypothesis
is introduced on the smooth algebra. -/
theorem isReduced_of_smooth_field
    (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] : IsReduced A := by
  classical
  let s : Set A := {f | IsReduced (Localization.Away f)}
  have hs : Ideal.span s = ⊤ := by
    by_contra H
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ H
    obtain ⟨f, hfm, n, halg, htower, hetale⟩ :=
      Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := m)
    letI := halg
    letI := htower
    letI := hetale
    have hf : f ∈ s :=
      isReduced_of_flat_unramified_domain (MvPolynomial (Fin n) k) (Localization.Away f)
    exact hfm (hsm (Ideal.subset_span hf))
  letI (f : s) : IsReduced (Localization.Away f.val) := f.property
  exact isReduced_of_injective (algebraMap A (Π f : s, Localization.Away f.val))
    (Localization.algebraMap_injective_of_span_eq_top s hs)

/-- In a finite type algebra over an algebraically closed field, vanishing
at every actual field-valued algebra point is exactly nilpotence. -/
theorem isNilpotent_iff_all_algebraPoints_zero
    (k A : Type*) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) :
    IsNilpotent a ↔ ∀ φ : A →ₐ[k] k, φ a = 0 := by
  constructor
  · intro ha φ
    exact (ha.map φ).eq_zero
  · intro ha
    letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
    change a ∈ (⊥ : Ideal A).radical
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    intro m hm
    letI : m.IsMaximal := hm.2
    letI : Field (A ⧸ m) := Ideal.Quotient.field m
    letI : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
    let ψ : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
    have hψ : ψ (Ideal.Quotient.mk m a) = 0 := ha (ψ.comp (Ideal.Quotient.mkₐ k m))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (ψ.injective (by simpa using hψ))

/-- Genuine algebra points detect equality in any reduced finite type
algebra over an algebraically closed field. -/
theorem algebraPoints_evaluation_injective
    (k A : Type*) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] :
    Function.Injective (fun a : A => fun φ : A →ₐ[k] k => φ a) := by
  intro a b h
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply (isNilpotent_iff_all_algebraPoints_zero k A (a - b)).mpr
  intro φ
  rw [map_sub, sub_eq_zero]
  exact congr_fun h φ

/-- For smooth algebras over an algebraically closed field, point detection
follows from smoothness itself. -/
theorem smoothAlgebraPoints_evaluation_injective
    (k A : Type*) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] :
    Function.Injective (fun a : A => fun φ : A →ₐ[k] k => φ a) := by
  letI := isReduced_of_smooth_field k A
  exact algebraPoints_evaluation_injective k A

end ArithCoh.Archimedean
