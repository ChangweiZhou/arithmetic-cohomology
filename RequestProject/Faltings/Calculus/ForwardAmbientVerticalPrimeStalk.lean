import RequestProject.Faltings.Calculus.ForwardOriginalBaseResidueKernel
import RequestProject.Faltings.Calculus.ForwardHorizontalVerticalLocalIdeals
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Ideal.Maps

/-!
# Faltings 1984 §2: the ORIGINAL surface vertical immersion kills the base prime

The upstream branch has proved the *horizontal* finite-fibre kernel
  ker(O_E,e -> O_Ev,z) = (v Γ(E))_e
under its actual affine-stalk localization equivalence.

The missing opposite term in the H×V local ideal comparison is the
original VERTICAL SURFACE immersion
  X_v = X ×_(Spec O_K) Spec κ(v)  --> X.

Here we work on the original X and its genuine geometric fibre,
not on a synthetic finite-algebra model:

1. The base residue evaluation O_K -> κ(v) kills exactly v.
2. From the ACTUAL pullback square, the composite
   O_K -> Γ(X,⊤) -> Γ(X_v,⊤) kills v.
3. By the ORIGINAL germ/stalk naturality square, the image of v in
   O_X,x is contained in ker(O_X,x -> O_Xv,w), for every true point w.
4. Specialize to the original H×V point z; map the inclusion along
   the genuine horizontal immersion E.ι.

This is the nontrivial ONE-SIDED ambient vertical ideal containment,
not the assumed final stalk-kernel equality. To close that equality
one must still identify the original O_K-action on O_E,e with the
localization of B = Γ(E.D,⊤) under the pinned affine stalk equivalence.

No hKernel, hLength, Green metric, determinant isometry, or RR/Noether
assertion is assumed. Source-level Lean WIP; typecheck/axiom audit pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- The ACTUAL base action on the original arithmetic surface's
global sections, induced by its structural scheme morphism C.f.
No arbitrary ring map from O_K is passed by the caller. -/
noncomputable def originalSurfaceBaseGlobalRingHom
    (C : ProjectiveFlatRelativeCurve K) :
    𝓞 K →+* Γ(C.X, ⊤) :=
  (C.f.appTop).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom)

/-- The ORIGINAL base scalar at a true surface point x, obtained
from the original structural morphism and the actual stalk germ. -/
noncomputable def originalSurfaceBaseStalkRingHom
    (C : ProjectiveFlatRelativeCurve K) (x : C.X) :
    𝓞 K →+* C.X.presheaf.stalk x :=
  (C.X.presheaf.germ ⊤ x trivial).hom.comp
    (originalSurfaceBaseGlobalRingHom C)

/-- The original scheme-theoretic vertical fibre kills every
scalar in v already on its GLOBAL FUNCTIONS. This is forced by
the genuine Cartesian square with Spec(κ(v)), and by the previously
proved kernel of the ORIGINAL residue-evaluation homomorphism. -/
theorem originalVerticalFibre_basePrime_zero_global
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (r : 𝓞 K) (hr : r ∈ v.asIdeal) :
    ((C.f.fiberι (originalFiniteBasePrime v)).appTop).hom
        (originalSurfaceBaseGlobalRingHom C r) = 0 := by
  let S := Spec (CommRingCat.of (𝓞 K))
  let vp := originalFiniteBasePrime v
  let F := S.residueField vp
  let g : Spec F ⟶ S := S.fromSpecResidueField vp
  let j := C.f.fiberι vp
  let u := C.f.fiberToSpecResidueField vp
  have hv : originalBaseSchemeResidueRingHom vp r = 0 := by
    apply RingHom.mem_ker.mp
    rw [originalFinitePrime_baseResidueRingHom_ker v]
    exact hr
  have hspec : g =
      Spec.map (CommRingCat.ofHom (originalBaseSchemeResidueRingHom vp)) :=
    (originalBaseSchemeResidue_specMap vp).symm
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (originalBaseSchemeResidueRingHom vp))
  rw [← hspec] at hnat
  have hbase :
      (g.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom) r) = 0 := by
    have h := congrArg
      (fun k : (CommRingCat.of (𝓞 K)) ⟶ Γ(Spec F, ⊤) => k.hom r)
      hnat
    simpa only [CommRingCat.hom_comp, hv, map_zero] using h.symm
  have hsquare : j ≫ C.f = u ≫ g := by
    change pullback.fst C.f g ≫ C.f =
      pullback.snd C.f g ≫ g
    exact pullback.condition C.f g
  have happ := congrArg
    (fun k : C.f.fiber vp ⟶ S => k.appTop) hsquare
  have heval := congrArg
    (fun k : Γ(S, ⊤) ⟶ Γ(C.f.fiber vp, ⊤) =>
      k.hom (((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom) r))
    happ
  change
    (j.appTop).hom
      ((C.f.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom) r)) =
    (u.appTop).hom
      ((g.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom) r))
    at heval
  change
    (j.appTop).hom
      ((C.f.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom) r)) = 0
  rw [heval, hbase, map_zero]

/-- At an ACTUAL point w of the ORIGINAL surface's vertical fibre,
every base scalar from v maps to zero in the fibre local ring.
The point is not assumed closed, regular, reduced or degree one.
The result is obtained by applying the pinned Scheme.Hom
germ/stalk naturality to the already proved global vanishing. -/
theorem originalVerticalFibre_basePrime_zero_stalk
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (w : C.f.fiber (originalFiniteBasePrime v))
    (r : 𝓞 K) (hr : r ∈ v.asIdeal) :
    ((C.f.fiberι (originalFiniteBasePrime v)).stalkMap w).hom
      (originalSurfaceBaseStalkRingHom C
        ((C.f.fiberι (originalFiniteBasePrime v)) w) r) = 0 := by
  let vp := originalFiniteBasePrime v
  let j := C.f.fiberι vp
  have hglobal := originalVerticalFibre_basePrime_zero_global C v r hr
  have hgerm := congrArg
    (fun a : Γ(C.f.fiber vp, ⊤) =>
      ((C.f.fiber vp).presheaf.germ ⊤ w trivial).hom a) hglobal
  change
    (j.stalkMap w).hom
      ((C.X.presheaf.germ ⊤ (j w) trivial).hom
        (originalSurfaceBaseGlobalRingHom C r)) = 0
  rw [Scheme.Hom.germ_stalkMap_apply j ⊤ w (by simp)]
  simpa only [Scheme.Hom.appTop, map_zero] using hgerm

/-- The original vertical immersion ideal on X contains the
extension of the genuine arithmetic base prime v in O_X,x.
This is a one-sided IDEAL theorem derived from the real fibre
map, not a postulated equality of intersection numbers. -/
theorem originalVerticalFibre_basePrime_le_stalkKernel
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (w : C.f.fiber (originalFiniteBasePrime v)) :
    v.asIdeal.map
        (originalSurfaceBaseStalkRingHom C
          ((C.f.fiberι (originalFiniteBasePrime v)) w)) ≤
      RingHom.ker (((C.f.fiberι (originalFiniteBasePrime v)).stalkMap w).hom) := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  exact originalVerticalFibre_basePrime_zero_stalk C v w r hr

/-- Source-specific ambient vertical inclusion at a TRUE
horizontal × vertical intersection point of the original
arithmetic surface. Its target is the EXISTING original ideal
kernel, not a new stalk model. -/
theorem originalHorizontalVertical_basePrime_le_localVerticalIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    v.asIdeal.map
      (originalSurfaceBaseStalkRingHom C
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z)) ≤
      originalHorizontalVertical_localVerticalIdeal C E
        (originalFiniteBasePrime v) z := by
  let vp := originalFiniteBasePrime v
  let w := originalHorizontalVerticalMeetingToVerticalFibre C E vp z
  have hpoint := originalHorizontalVerticalMeeting_verticalPoint C E vp z
  have h := originalVerticalFibre_basePrime_le_stalkKernel C v w
  simpa only [originalHorizontalVertical_localVerticalIdeal, vp, w] using
    (hpoint ▸ h)

/-- Map the ACTUAL vertical-surface prime inclusion through the
ORIGINAL horizontal Cartier closed-immersion stalk map. This is
the genuine one-sided source ideal inequality needed before the
remaining affine-localization compatibility closes hKernel. -/
theorem originalHorizontalVertical_basePrime_le_imageVerticalIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    (v.asIdeal.map
      (originalSurfaceBaseStalkRingHom C
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))).map
        ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι
          (originalFiniteBasePrime v) z)).hom) ≤
      (originalHorizontalVertical_localVerticalIdeal C E
        (originalFiniteBasePrime v) z).map
          ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι
            (originalFiniteBasePrime v) z)).hom) := by
  exact Ideal.map_mono
    (originalHorizontalVertical_basePrime_le_localVerticalIdeal C E v z)

end ArithCoh.Faltings.Calculus
