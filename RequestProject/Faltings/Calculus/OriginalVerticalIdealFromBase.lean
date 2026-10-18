import RequestProject.Faltings.Calculus.ForwardVerticalIdealSheafBaseChange
import RequestProject.Faltings.Calculus.ForwardVerticalKernelInclusion
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Faltings 1984, §2: the actual vertical ideal comes from the closed base prime

Fix the ORIGINAL arithmetic curve C/X over Spec(O_K), a genuine nonzero
base prime v, and an original relative horizontal effective Cartier
divisor E. The vertical fibre X_v is the actual scheme-theoretic
pullback of the closed immersion Spec(kappa(v)) -> Spec(O_K).

The existing original-vertical files build the intrinsic ideal sheaf
I_v = ker(X_v -> X) and its base change to E; however, the missing
local H×V stalk intersection compares kernels in
O_(X,x) and O_(E,e) with the prime ideal at v.

The first reverse leaf is to identify the SAME I_v with the ideal
pulled back directly from the closed base residue point, rather
than introducing a new vertical ideal or numerical component model.
The Mathlib closed-immersion pullback kernel theorem applies to
the ACTUAL curve structure map and the ACTUAL base residue point.

Applying the functorial comap_comp identity to the real horizontal
Cartier immersion yields the direct equality
  I_v|_E = I_(v).comap(E.ι >> C.f).
Finally the actual meeting-fibre closed immersion kernel equals
the SAME pulled-back base ideal on E, not merely an equality
of underlying supports.

These are equalities of original quasi-coherent ideal SHEAVES,
including the nonreduced special fibre. The remaining mathematical
leaf is to identify their localized germs with the exact
stalk-map ideal image and close the H×V local length theorem.
No original surface intersection pairing or RR increment is assumed.

Uncompiled source candidate U; no Lean/Lake/CI/kernel acceptance.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL vertical fibre ideal in the ORIGINAL arithmetic
surface X is the pullback of the ideal of the actual residue-field
point of Spec(O_K).  No Cartier generator or horizontal divisor
is required for this identity. -/
theorem originalVerticalFibreIdealSheaf_eq_basePrimeComap
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    originalVerticalFibreIdealSheaf C v =
      (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
          (originalFiniteBasePrime v)).ker).comap C.f := by
  let s := originalFiniteBasePrime v
  let j := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s
  letI : IsClosedImmersion j :=
    originalFiniteBasePrime_isClosedImmersion v
  change (pullback.fst C.f j).ker = j.ker.comap C.f
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j C.f

/-- The ORIGINAL vertical fibre ideal, restricted to the genuine
horizontal Cartier divisor E, is pulled back DIRECTLY from the
SAME closed base prime via the composite E.ι >> C.f.

This is an equality of ideal sheaves on the actual E.D, not an
assertion about a chosen finite coordinate-algebra quotient. -/
theorem originalVerticalFibreIdealSheaf_onHorizontal_eq_basePrimeComap
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (originalVerticalFibreIdealSheaf C v).comap E.ι =
      (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
          (originalFiniteBasePrime v)).ker).comap (E.ι ≫ C.f) := by
  rw [originalVerticalFibreIdealSheaf_eq_basePrimeComap C v]
  exact (Scheme.IdealSheafData.comap_comp
    ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
      (originalFiniteBasePrime v)).ker E.ι C.f).symm

/-- The kernel of the ACTUAL closed immersion of the horizontal
finite-place fibre E_v -> E is the SAME base-prime ideal sheaf
pulled back along the original horizontal structure map.

In particular the scheme-theoretic E_v retains all nonreduced
intersection lengths; this is not a topological fibre claim. -/
theorem originalHorizontalVertical_meetingFibreKer_eq_basePrimeComap
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).ker =
      (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)).ker).comap (E.ι ≫ C.f) := by
  let s := originalFiniteBasePrime v
  let j := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s
  letI : IsClosedImmersion j :=
    originalFiniteBasePrime_isClosedImmersion v
  change (pullback.fst (E.ι ≫ C.f) j).ker =
    j.ker.comap (E.ι ≫ C.f)
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j (E.ι ≫ C.f)

/-- The two constructions of the original horizontal/vertical
intersection ideal sheaf on E.D coincide. The left is the
scheme-theoretic meeting-fibre immersion kernel; the right is
the original vertical surface ideal restricted to E.

It is a derived sheaf identity, not a supplied stalk-kernel
hypothesis. -/
theorem originalHorizontalVertical_meetingFibreKer_eq_verticalComap
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).ker =
      (originalVerticalFibreIdealSheaf C v).comap E.ι := by
  calc
    ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).ker =
      (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)).ker).comap (E.ι ≫ C.f) :=
        originalHorizontalVertical_meetingFibreKer_eq_basePrimeComap C E v
    _ = (originalVerticalFibreIdealSheaf C v).comap E.ι :=
      (originalVerticalFibreIdealSheaf_onHorizontal_eq_basePrimeComap
        C E v).symm

end ArithCoh.Faltings.Calculus
