module

public import RequestProject.PNCohomology.CohomologyIsoCore
public import RequestProject.DRR.Divisor.H0LinearSectionsCore

/-! Exact native original H0 comparison squares, with the actual module-sheaf
map and its R-linear scalar restrictions. Source candidate pending checks. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Abelian
attribute [local instance] RestrictScalars.moduleOrig
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

section NativeH0Functoriality

variable {Y : Scheme.{0}} {R : Type} [CommRing R]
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
      (((rsLinearEquiv R Γ(Y, ⊤) Γ(L, ⊤)).trans
        ((appLinearEquiv f ⊤).trans
          (rsLinearEquiv R Γ(Y, ⊤) Γ(L', ⊤)).symm)).restrictScalars R) := by
  apply LinearEquiv.ext
  intro x
  change
    H0Sec phi L' ((ArithCoh.PNCoh.HR_linearEquiv_of_iso phi f 0) x) =
    f.hom.app ⊤ (H0Sec phi L x)
  exact originalH0Sec_HRlinearIso_natural phi f x

end NativeH0Functoriality

end ArithCoh.Mumford.OriginalS6Divisor
