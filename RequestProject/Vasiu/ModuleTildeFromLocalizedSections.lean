import RequestProject.Vasiu.SheafIsoOfBasis
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # The canonical affine module comparison from actual localization

If the actual top-to-basic-open restrictions localize, then the canonical
counit from the tilde of global sections is an isomorphism. Its basic-open
components are identified with the unique linear equivalences of localizations.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} (M : (Spec R).Modules)

/-- Abstract affine sheaf morphisms are detected on actual basic opens. -/
theorem isIso_of_affine_basicOpen_components {N : (Spec R).Modules} (f : M ⟶ N)
    (h : ∀ r : R, IsIso ((modulesSpecToSheaf.map f).val.app
      (op (PrimeSpectrum.basicOpen r)))) : IsIso f := by
  letI : IsIso (modulesSpecToSheaf.map f) :=
    TopCat.Sheaf.isIso_of_basis_components
      (C := ModuleCat R) (X := (Spec R).toTopCat)
      (F := modulesSpecToSheaf.obj M) (G := modulesSpecToSheaf.obj N)
      (fun r : R => PrimeSpectrum.basicOpen r)
      PrimeSpectrum.isBasis_basic_opens (modulesSpecToSheaf.map f) h
  exact SpecModulesToSheafFullyFaithful.isIso_of_isIso_map f

/-- The genuine canonical counit is an isomorphism on each basic open. -/
theorem isIso_fromTildeΓ_basicOpen (r : R)
    (h : IsLocalizedModule (Submonoid.powers r)
      (((modulesSpecToSheaf.obj M).presheaf.map
        (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).hom)) :
    IsIso ((modulesSpecToSheaf.map M.fromTildeΓ).val.app (op (PrimeSpectrum.basicOpen r))) := by
  letI := h
  let f := (tilde.toOpen ((modulesSpecToSheaf.obj M).presheaf.obj (op ⊤))
    (PrimeSpectrum.basicOpen r)).hom
  let g := ((modulesSpecToSheaf.obj M).presheaf.map
    (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).hom
  let e := IsLocalizedModule.linearEquiv (Submonoid.powers r) f g
  have he : e.toLinearMap =
      ((modulesSpecToSheaf.map M.fromTildeΓ).val.app (op (PrimeSpectrum.basicOpen r))).hom := by
    apply IsLocalizedModule.ext (Submonoid.powers r) f (IsLocalizedModule.map_units g)
    ext x
    change e (f x) =
      ((modulesSpecToSheaf.map M.fromTildeΓ).val.app (op (PrimeSpectrum.basicOpen r))) (f x)
    rw [IsLocalizedModule.linearEquiv_apply]
    exact (ConcreteCategory.congr_hom (M.toOpen_fromTildeΓ_app (PrimeSpectrum.basicOpen r)) x).symm
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective
    (((modulesSpecToSheaf.map M.fromTildeΓ).val.app (op (PrimeSpectrum.basicOpen r))).hom)
  rw [← he]
  exact e.bijective

/-- The original module sheaf is the tilde of its actual global sections. -/
theorem isIso_fromTildeΓ_of_localized_restrictions
    (h : ∀ r : R, IsLocalizedModule (Submonoid.powers r)
      (((modulesSpecToSheaf.obj M).presheaf.map
        (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).hom)) :
    IsIso M.fromTildeΓ := by
  exact isIso_of_affine_basicOpen_components _ M.fromTildeΓ
    (fun r => isIso_fromTildeΓ_basicOpen (R := R) M r (h r))

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.isIso_fromTildeΓ_basicOpen
#print axioms AlgebraicGeometry.Scheme.Modules.isIso_fromTildeΓ_of_localized_restrictions
