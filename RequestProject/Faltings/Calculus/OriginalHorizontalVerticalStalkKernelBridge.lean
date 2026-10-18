import RequestProject.Faltings.Calculus.ClosedImmersionStalkKernel
import RequestProject.Faltings.Calculus.OriginalVerticalIdealFromBase
import RequestProject.Faltings.Calculus.OriginalVerticalFibreSectionKernel

/-!
# Faltings 1984 §2 — the original horizontal/vertical STALK KERNEL

Use the independently added affine closed-immersion stalk-kernel theorem
at its FIRST actual arithmetic consumer, not a duplicate generic
localization argument.

For the original finite-flat horizontal Cartier divisor E and the
actual vertical residue prime v of the number field K, the true
meeting fibre j:E_v -> E is a closed immersion of schemes, and E is
AFFINE because it is finite over Spec(O_K).

The proved original closed-immersion theorem identifies the kernel
of the ACTUAL native stalk map at every point z of E_v as the germ
extension of its section-ring kernel on E. The earlier actual
`originalVerticalFibreSection_kernel` computes this section kernel
as the extension of the true Dedekind base residue-prime ideal.

Moreover `originalHorizontalVertical_meetingFibreKer_eq_verticalComap`
already identifies the original ideal SHEAF of this meeting immersion
with the pullback of the TRUE original surface vertical-fibre ideal
along E.ι. Combining these yields the original desired local
kernel equalities at every native E-stalk; no artificial affine
point-to-polynomial ring or new stalk-kernel condition is assumed.

The next distinct step is to compare these ideals with the
SURFACE stalk intersection quotient and prove the residue-weighted
Artinian length and vertical Euler-characteristic increment.
Nothing here claims those final results.

Source-level U candidate, no Lean/Lake/kernel acceptance.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- For the ACTUAL original scheme point z of the finite-place
horizontal/vertical meeting E_v, the kernel of the native scheme
stalk map O_(E,j(z)) -> O_(E_v,z) is the germ of the SAME true
finite-place base-prime ideal in Γ(E,O).

No stalk comparison premise; it is supplied by the
general original affine closed-immersion stalk theorem. -/
theorem originalHorizontalVertical_meeting_stalkKernel_basePrime
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : (E.ι ≫ C.f).fiber (originalFiniteBasePrime v)) :
    let s := originalFiniteBasePrime v
    let j := (E.ι ≫ C.f).fiberι s
    RingHom.ker (j.stalkMap z).hom =
      ((RingHom.ker
        (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
          (E.ι ≫ C.f).appTop.hom).map
            (E.D.presheaf.germ ⊤ (j z) trivial).hom := by
  dsimp only
  let s := originalFiniteBasePrime v
  let j := (E.ι ≫ C.f).fiberι s
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    originalFiniteBasePrime_isClosedImmersion v
  letI : IsClosedImmersion j := by
    change IsClosedImmersion
      (pullback.fst (E.ι ≫ C.f)
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))
    infer_instance
  have h := closedImmersion_stalkMap_kernel_of_isAffine j z
  change RingHom.ker (j.stalkMap z).hom =
      (RingHom.ker j.appTop.hom).map
        (E.D.presheaf.germ ⊤ (j z) trivial).hom at h
  rw [originalVerticalFibreSection_kernel C.f E v] at h
  exact h

/-- The SAME original native stalk kernel is the germ extension
of the TRUE vertical surface ideal sheaf restricted along E.ι.
This uses the existing exact original ideal-sheaf identity, and
the genuine affine-closed-immersion `ker_apply`.

This remains a statement in the actual horizontal divisor stalk;
the further quotient in the ambient SURFACE local ring has to be
constructed separately. -/
theorem originalHorizontalVertical_meeting_stalkKernel_surfaceIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : (E.ι ≫ C.f).fiber (originalFiniteBasePrime v)) :
    let j := (E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)
    let Utop : E.D.affineOpens := ⟨⊤, isAffineOpen_top E.D⟩
    RingHom.ker (j.stalkMap z).hom =
      (((originalVerticalFibreIdealSheaf C v).comap E.ι).ideal Utop).map
        (E.D.presheaf.germ ⊤ (j z) trivial).hom := by
  dsimp only
  let s := originalFiniteBasePrime v
  let j := (E.ι ≫ C.f).fiberι s
  let Utop : E.D.affineOpens := ⟨⊤, isAffineOpen_top E.D⟩
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    originalFiniteBasePrime_isClosedImmersion v
  letI : IsClosedImmersion j := by
    change IsClosedImmersion
      (pullback.fst (E.ι ≫ C.f)
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))
    infer_instance
  have hStalk := closedImmersion_stalkMap_kernel_of_isAffine j z
  have hTop : j.ker.ideal Utop = RingHom.ker j.appTop.hom := by
    simpa only [Utop] using (Scheme.Hom.ker_apply j Utop)
  have hSheaf : j.ker = (originalVerticalFibreIdealSheaf C v).comap E.ι :=
    originalHorizontalVertical_meetingFibreKer_eq_verticalComap C E v
  have hIdeal := congrArg (fun I : E.D.IdealSheafData => I.ideal Utop) hSheaf
  calc
    RingHom.ker (j.stalkMap z).hom =
        (RingHom.ker j.appTop.hom).map
          (E.D.presheaf.germ ⊤ (j z) trivial).hom := hStalk
    _ = (j.ker.ideal Utop).map
          (E.D.presheaf.germ ⊤ (j z) trivial).hom := by rw [hTop]
    _ = (((originalVerticalFibreIdealSheaf C v).comap E.ι).ideal Utop).map
          (E.D.presheaf.germ ⊤ (j z) trivial).hom := by rw [hIdeal]

end ArithCoh.Faltings.Calculus
