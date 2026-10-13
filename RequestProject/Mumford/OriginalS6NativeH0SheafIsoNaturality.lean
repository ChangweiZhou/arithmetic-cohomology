module

public import RequestProject.Mumford.OriginalS6H0IntrinsicAtlasNaturality
public import RequestProject.PNCohomology.TwistResolution
public import RequestProject.SheafCohomology.H0Sections
public import RequestProject.DRR.Divisor.NormLineTensor

/-!
# H13: NATIVE H⁰ sheaf-iso transport equals the actual map on sections

The H12 source candidates established that the original Cartier
H0-to-chart maps are natural when constructed as

  quotientH0ToSections ; originalIntrinsicOmegaChartEquiv.

However the ORIGINAL S6 `quotientH0ToChartSections` was
defined differently: it starts with the native
`PNCoh.HR_linearEquiv_of_iso` on derived cohomology and
then applies the native `Divisor.H0LinearEquiv`.

The two constructions have not been identified. This is the
exact gap preventing H12's semilinear comparison from applying
to the actual original S6 determinant bases, and cannot be
replaced by abstract equality of determinant lines.

This module computes the genuine degree-zero cohomology
comparison on each original H0 element. By unfolding the
NATIVE `HR_linearEquiv_of_iso` and `H0Sec` and using the
already proved `SheafCoh.H0AddEquiv_comp_mk₀`,
we obtain the exact commuting square

   HR(phi,L,0) --HR_linearEquiv_of_iso(phi,f,0)--> HR(phi,L',0)
       | H0Sec                                   | H0Sec
       v                                         v
       Gamma(L,top) --f.hom.app(top)--> Gamma(L',top).

There is no chosen cohomology map: the top arrow is exactly
the original `H'mapR` on the real module-sheaf morphism.

The second theorem translates this to the ACTUAL R-linear
`H0LinearEquiv` with its native RestrictScalars wrapper.

Uncompiled Lean SOURCE CANDIDATE. No Lean/Lake/CI or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

section NativeH0Functoriality

variable {Y : Scheme.{0}} {R : Type*} [CommRing R]
  (phi : R →+* Γ(Y, ⊤))
  {L L' : Y.Modules}

/-- **Actual native degree-zero cohomology / section naturality.**
The REAL `H'mapR` underlying the original
`PNCoh.HR_linearEquiv_of_iso` commutes with the actual
module-sheaf global section map, with no comparison
scalar or determinant assumption. -/
theorem originalH0Sec_HRlinearIso_natural
    (f : L ≅ L')
    (x : HR phi L 0) :
    H0Sec phi L' ((ArithCoh.PNCoh.HR_linearEquiv_of_iso phi f 0) x) =
      f.hom.app ⊤ (H0Sec phi L x) := by
  change
    H0AddEquiv (modAb L') ⊤
      (H'map ((SheafOfModules.toSheaf _).map f.hom) 0 ⊤ x) =
    ((SheafOfModules.toSheaf _).map f.hom).val.app (op (⊤ : Y.Opens))
      (H0AddEquiv (modAb L) ⊤ x)
  change
    H0AddEquiv (modAb L') ⊤
      (x.comp (Ext.mk₀ ((SheafOfModules.toSheaf _).map f.hom)) (add_zero 0)) =
    ((SheafOfModules.toSheaf _).map f.hom).val.app (op (⊤ : Y.Opens))
      (H0AddEquiv (modAb L) ⊤ x)
  exact H0AddEquiv_comp_mk₀ (⊤ : Y.Opens)
    x ((SheafOfModules.toSheaf _).map f.hom)

variable [Algebra R Γ(Y, ⊤)]
  (hphi : ∀ r : R, algebraMap R Γ(Y, ⊤) r = phi r)

/-- The corresponding REAL R-LINEAR diagram including the
original `RestrictScalars` wrappers in `H0LinearEquiv`:
an original sheaf-iso map on H0 is exactly the native
map of the same original sections. -/
theorem originalH0LinearEquiv_natural
    (f : L ≅ L') :
    (ArithCoh.PNCoh.HR_linearEquiv_of_iso phi f 0).trans
      (H0LinearEquiv phi hphi L') =
    (H0LinearEquiv phi hphi L).trans
      ((rsLinearEquiv R Γ(Y, ⊤) Γ(L, ⊤)).trans
        ((appLinearEquiv f ⊤).trans
          (rsLinearEquiv R Γ(Y, ⊤) Γ(L', ⊤)).symm)).restrictScalars R := by
  apply LinearEquiv.ext
  intro x
  change
    H0Sec phi L' ((ArithCoh.PNCoh.HR_linearEquiv_of_iso phi f 0) x) =
    f.hom.app ⊤ (H0Sec phi L x)
  exact originalH0Sec_HRlinearIso_natural phi f x

end NativeH0Functoriality

end ArithCoh.Mumford.OriginalS6Divisor
