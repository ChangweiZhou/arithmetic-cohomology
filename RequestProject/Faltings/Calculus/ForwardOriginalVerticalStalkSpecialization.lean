import RequestProject.Faltings.Calculus.ForwardOriginalStalkPrimeLocalization
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalFactorPoints
import RequestProject.Faltings.Calculus.ForwardOriginalMeetingBaseUniformizer
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Topology.Sheaves.Stalks

/-!
# Faltings §2 — ORIGINAL arithmetic base scalar commutes with specialization

The local-global Weil multiplicity comparison is reduced
to naturality of the ORIGINAL base scalar in the actual
localization equivalence between the two scheme stalks.

The first half of that equality is PURE SHEAF GEOMETRY:
for the original structure morphism C.f:X→Spec(O_K),
a generization y specializing to x, and a scalar r
in the base stalk, we have the naturality square

          O_(Spec O_K,f(x)) --- f_x# ---> O_(X,x)
                   |                         |
                   | specialization          | specialization
                   v                         v
          O_(Spec O_K,f(y)) --- f_y# ---> O_(X,y).

If f(x)=f(y)=v, the left specialization is the
IDENTITY (up to canonical equality transport).
Thus the structural vertical uniformizer π_x
maps to the SAME canonical base scalar π_y under
the original surface-stalk specialization.

Here we explicitly invoke pinned
`Scheme.Hom.stalkSpecializes_stalkMap_apply`
and `TopCat.Presheaf.stalkSpecializes_refl`,
not a presumed equality of local Weil orders.

The ONLY remaining geometric lemma needed to close
global Weil multiplicity transport is that the
constructed ring equivalence

     O_(X,y) ≃ (O_(X,x))_P

sends this TRUE specialization map to the
canonical localization `algebraMap`.
That is a single base-free stalk-map naturality
statement about `Scheme.fromSpecStalk`, not a
numerical intersection condition.

No compilation or kernel checking was performed.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

/-- In a scheme, when two points are LITERALLY EQUAL,
the canonical map between their stalks induced by
specialization agrees with the equality transport.
This follows from stalkSpecializes_refl. -/
theorem originalScheme_stalkSpecializes_samePoint
    (S : Scheme) {a b : S} (hab : a = b)
    (h : a ⤳ b)
    (r : S.presheaf.stalk b) :
    (S.presheaf.stalkSpecializes h).hom r =
      (hab.symm ▸ r) := by
  cases hab
  have heq : h = specializes_refl a := Subsingleton.elim _ _
  subst h
  simp only [TopCat.Presheaf.stalkSpecializes_refl,
    CommRingCat.id_apply]

/-- GENUINE source scheme-map naturality when the two
source points specialize AND their original structural
base points coincide.

The scalar on the left belongs to the ORIGINAL
base stalk, not a freely chosen ring map. -/
theorem originalScheme_baseStalkScalar_specialization
    {X S : Scheme} (f : X ⟶ S)
    {x y : X} (h : y ⤳ x)
    (heq : f y = f x)
    (r : S.presheaf.stalk (f x)) :
    (X.presheaf.stalkSpecializes h).hom
      ((f.stalkMap x).hom r) =
    (f.stalkMap y).hom (heq.symm ▸ r) := by
  have hBase :
      (S.presheaf.stalkSpecializes
        (f.base.hom.map_specializes h)).hom r =
      (heq.symm ▸ r) :=
    originalScheme_stalkSpecializes_samePoint S heq
      (f.base.hom.map_specializes h) r
  have hNat :=
    f.stalkSpecializes_stalkMap_apply y x h r
  calc
    (X.presheaf.stalkSpecializes h).hom
        ((f.stalkMap x).hom r) =
      (f.stalkMap y).hom
        ((S.presheaf.stalkSpecializes
          (f.base.hom.map_specializes h)).hom r) := hNat.symm
    _ = (f.stalkMap y).hom (heq.symm ▸ r) := by
      rw [hBase]

variable {K : Type*} [Field K] [NumberField K]

/-- SOURCE-SPECIFIC original base uniformizer naturality
between an actual vertical global point y and a
meeting point x specialized by y.

Both are above the SAME original nonzero base prime
v; the equality is derived from the true morphism
C.f, not from an extraneous hBaseSquare field. -/
theorem originalSurface_verticalUniformizer_specializes
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {x y : C.X} (h : y ⤳ x)
    (hx : C.f x = originalFiniteBasePrime v)
    (hy : C.f y = originalFiniteBasePrime v) :
    (C.X.presheaf.stalkSpecializes h).hom
      ((C.f.stalkMap x).hom
        (hx.symm ▸ originalFinitePrime_baseStalkUniformizer v)) =
    (C.f.stalkMap y).hom
      (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v) := by
  let r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (C.f x) :=
    hx.symm ▸ originalFinitePrime_baseStalkUniformizer v
  have heq : C.f y = C.f x := hy.trans hx.symm
  have h :=
    originalScheme_baseStalkScalar_specialization C.f h heq r
  simpa only [r, hx, hy] using h

end ArithCoh.Faltings.Calculus
