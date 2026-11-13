import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairInvariantCocycle
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Invariants genuinely commute with localization at a FIXED denominator

Suppose A→B is an ACTUAL localization away from s∈A, and two k-algebra
involutions τA,τB commute with its algebra map. Assume τA(s)=s.
Let SA=A^{τA} and SB=B^{τB}, the actual fixed SUBALGEBRAS (not
quotients of artificial quadratic model rings).

We prove SA→SB itself satisfies the UNIVERSAL localization predicate
 IsLocalization.Away (s:SA) SB.
No domain hypothesis, no assumption that s is a non-zero-divisor,
and no division by 2 is needed: it works with nilpotents.

The first genuine leaf is that the inverse of the localized unit
(algebraMap A B s) is τB-fixed. The second is that any fixed element
b in B admits an ordinary localized representation with numerator a,
and a may be made fixed by multiplying by a further power of s:
if b*s^n=a, applying τ gives equality of a and τA a after localization.
The pinned IsLocalization.Away.exists_of_eq clears that equality with s^m.

The third leaf is equalities in fixed localization: if fixed
numerators become equal in B, the same pinned existence-of-powers
criterion produces equality in SA. The pinned constructor
IsLocalization.Away.mk then proves the actual universal localization
property, giving the canonical algebra equivalence
    Localization.Away (s:SA) ≃ₐ[SA] SB.

The next geometric leaf is NOT discharged by this theorem:
one must prove the ORIGINAL W_U∩W_V restriction is covered by
principal opens whose denominators lie in the actual invariant ring
and whose localizations are the corresponding original scheme
restrictions. Not every swap-invariant affine open is principal.

Source only (U); NO Lean/Lake/CI or axiom audit.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Archimedean

universe u v w

variable {k : Type u} {A : Type v} {B : Type w}
  [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

variable (τA : A ≃ₐ[k] A) (τB : B ≃ₐ[k] B)
  (hcompat : ∀ a : A,
    τB (algebraMap A B a) = algebraMap A B (τA a))

/-- The ORIGINAL fixed-subalgebra map induced from an ACTUAL
equivariant algebra morphism A→B. -/
noncomputable def originalInvolutiveFixedAlgebraMap :
    originalInvolutiveFixedSubalgebra τA →ₐ[k]
      originalInvolutiveFixedSubalgebra τB :=
  originalInvolutiveFixedSubalgebra_map τA τB
    (IsScalarTower.toAlgHom k A B)
    (fun a => (hcompat a).symm)

/-- For a real localization A→B by a fixed denominator s,
the induced map between the actual invariant subalgebras
is AGAIN a localization away from the same fixed element.

No torsion-freeness, reducedness, 2-invertibility or flat
rank-two hypothesis appears. -/
theorem originalInvolutiveFixedLocalization_isLocalization
    (s : A) (hs : τA s = s)
    [IsLocalization.Away s B] :
    let S := originalInvolutiveFixedSubalgebra τA
    let T := originalInvolutiveFixedSubalgebra τB
    letI : Algebra S T :=
      (originalInvolutiveFixedAlgebraMap τA τB hcompat).toRingHom.toAlgebra
    IsLocalization.Away (⟨s, hs⟩ : S) T := by
  let S := originalInvolutiveFixedSubalgebra τA
  let T := originalInvolutiveFixedSubalgebra τB
  let f := originalInvolutiveFixedAlgebraMap τA τB hcompat
  letI : Algebra S T := f.toRingHom.toAlgebra
  let sS : S := ⟨s, hs⟩
  have hσs : τB (algebraMap A B s) = algebraMap A B s := by
    rw [hcompat, hs]
  apply IsLocalization.Away.mk sS
  · -- the true localization inverse is invariant under the involution
    have hu : IsUnit (algebraMap A B s) :=
      IsLocalization.Away.algebraMap_isUnit s
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (algebraMap A B s) * τB v = 1 := by
      calc
        _ = τB ((algebraMap A B s) * v) := by
          rw [map_mul, hσs]
        _ = 1 := by rw [hv, map_one]
    have hfix : τB v = v :=
      hu.mul_left_cancel (hv'.trans hv.symm)
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(⟨v, hfix⟩ : T), ?_⟩
    apply Subtype.ext
    exact hv
  · -- lift each ACTUAL invariant fraction, clearing the
    -- denominator once more to make its numerator invariant
    intro t
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s (t : B)
    have heq : algebraMap A B a = algebraMap A B (τA a) := by
      calc
        algebraMap A B a = (t : B) * (algebraMap A B s) ^ n := ha.symm
        _ = τB ((t : B) * (algebraMap A B s) ^ n) := by
          rw [map_mul, map_pow, t.property, hσs]
        _ = algebraMap A B (τA a) := by rw [ha, hcompat]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq s heq
    have hfixed : τA (s ^ m * a) = s ^ m * a := by
      rw [map_mul, map_pow, hs]
      exact hm.symm
    refine ⟨n + m, (⟨s ^ m * a, hfixed⟩ : S), ?_⟩
    apply Subtype.ext
    change (t : B) * (algebraMap A B s) ^ (n + m) =
      algebraMap A B (s ^ m * a)
    calc
      (t : B) * (algebraMap A B s) ^ (n + m) =
          ((t : B) * (algebraMap A B s) ^ n) *
            (algebraMap A B s) ^ m := by rw [pow_add]; ring
      _ = (algebraMap A B a) * (algebraMap A B s) ^ m := by rw [ha]
      _ = algebraMap A B (s ^ m * a) := by
        rw [map_mul, map_pow]
        ring
  · -- equal fixed fractions satisfy the *same* power-clearance
    -- criterion; Subtype.ext retains all original nilpotents
    intro a b hab
    have heq : algebraMap A B (a : A) =
        algebraMap A B (b : A) :=
      congrArg Subtype.val hab
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq s heq
    refine ⟨n, ?_⟩
    apply Subtype.ext
    exact hn

/-- The canonical actual algebra equivalence of the two
localizations; it follows from the same universal IsLocalization
predicate, not from an assumed fraction-coordinate bijection. -/
noncomputable def originalInvolutiveFixedLocalization_equiv
    (s : A) (hs : τA s = s)
    [IsLocalization.Away s B] :
    let S := originalInvolutiveFixedSubalgebra τA
    let T := originalInvolutiveFixedSubalgebra τB
    letI : Algebra S T :=
      (originalInvolutiveFixedAlgebraMap τA τB hcompat).toRingHom.toAlgebra
    Localization.Away (⟨s,hs⟩ : S) ≃ₐ[S] T := by
  let S := originalInvolutiveFixedSubalgebra τA
  let T := originalInvolutiveFixedSubalgebra τB
  let f := originalInvolutiveFixedAlgebraMap τA τB hcompat
  letI : Algebra S T := f.toRingHom.toAlgebra
  letI : IsLocalization.Away (⟨s,hs⟩ : S) T :=
    originalInvolutiveFixedLocalization_isLocalization τA τB hcompat s hs
  exact IsLocalization.algEquiv
    (Submonoid.powers (⟨s,hs⟩ : S))
    (Localization.Away (⟨s,hs⟩ : S)) T

end ArithCoh.Archimedean
