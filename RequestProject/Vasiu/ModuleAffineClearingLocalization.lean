import RequestProject.Vasiu.ModuleOpenImmersionBasicOpenClearing
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Actual affine coefficient localization from denominator clearing

The coefficient action is the one in the actual affine global-section functor.
The comparison from scheme basic opens to prime-spectrum basic opens is the
canonical one, with its literal section transport.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} (M : (Spec R).Modules)

theorem affine_basicOpenRestriction_isLocalizedModule
    (h : HasBasicOpenClearing M ⊤) (r : R) :
    IsLocalizedModule (Submonoid.powers r)
      (((modulesSpecToSheaf.obj M).presheaf.map
        (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).hom) := by
  let c : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv r
  let j : (Spec R).basicOpen c ⟶ PrimeSpectrum.basicOpen r :=
    eqToHom (AlgebraicGeometry.basicOpen_eq_of_affine r)
  have hres (y : Γ(M, ⊤)) :
      M.presheaf.map j.op (M.presheaf.map (homOfLE le_top).op y) =
        M.presheaf.map (homOfLE ((Spec R).basicOpen_le c)).op y := by
    rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    congr 2
  have hcoeff : (Spec R).presheaf.map j.op
      ((Spec R).presheaf.map (homOfLE le_top).op c) =
        (Spec R).presheaf.map (homOfLE ((Spec R).basicOpen_le c)).op c := by
    rw [← ConcreteCategory.comp_apply, ← (Spec R).presheaf.map_comp]
    congr 2
  constructor
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (tilde.isUnit_algebraMap_end_basicOpen M r).pow n
  · intro x
    obtain ⟨n, y, hy⟩ := h.1 c (M.presheaf.map j.op x)
    refine ⟨⟨y, ⟨r ^ n, n, rfl⟩⟩, ?_⟩
    change HSMul.hSMul (α := Γ(Spec R, PrimeSpectrum.basicOpen r))
      (β := Γ(M, PrimeSpectrum.basicOpen r))
      ((Spec R).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso R).inv (r ^ n))) x =
        M.presheaf.map (homOfLE le_top).op y
    rw [map_pow, map_pow]
    apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
    rw [hres, M.map_smul, map_pow, hcoeff]
    exact hy.symm
  · intro x y hxy
    have hz : M.presheaf.map (homOfLE ((Spec R).basicOpen_le c)).op (x - y) = 0 := by
      rw [← hres, map_sub]
      change M.presheaf.map j.op
        ((((modulesSpecToSheaf.obj M).presheaf.map (homOfLE le_top).op).hom x) -
          (((modulesSpecToSheaf.obj M).presheaf.map (homOfLE le_top).op).hom y)) = 0
      rw [hxy, sub_self, map_zero]
    obtain ⟨n, hn⟩ := h.2 c (x - y) hz
    refine ⟨⟨r ^ n, n, rfl⟩, ?_⟩
    change HSMul.hSMul (α := Γ(Spec R, ⊤)) (β := Γ(M, ⊤))
        ((Spec R).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso R).inv (r ^ n))) x =
      HSMul.hSMul (α := Γ(Spec R, ⊤)) (β := Γ(M, ⊤))
        ((Spec R).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso R).inv (r ^ n))) y
    have hid : (homOfLE (show (⊤ : (Spec R).Opens) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) :=
      Subsingleton.elim _ _
    rw [hid, (Spec R).presheaf.map_id]
    change HSMul.hSMul (α := Γ(Spec R, ⊤)) (β := Γ(M, ⊤))
        ((Scheme.ΓSpecIso R).inv (r ^ n)) x =
      HSMul.hSMul (α := Γ(Spec R, ⊤)) (β := Γ(M, ⊤))
        ((Scheme.ΓSpecIso R).inv (r ^ n)) y
    rw [map_pow, ← sub_eq_zero, ← smul_sub]
    exact hn

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.affine_basicOpenRestriction_isLocalizedModule
