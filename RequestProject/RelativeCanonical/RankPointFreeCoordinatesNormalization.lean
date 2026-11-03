module

public import RequestProject.RelativeCanonical.GeometricComplexRankPointFibre
public import RequestProject.RelativeCanonical.FreeSheafSections

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Finite-free point coordinates and the actual sheaf projections

UNCOMPILED SOURCE-ONLY AUXILIARY; no kernel acceptance claim.

The proofs use the literal cocone defining tildeFinsupp, the literal
biproductIso defining freeSheafProjection, and naturality of the original
tilde/Gamma unit. No new finite-dimensional coordinate equivalence is chosen.
This file does not assert the final original all-subopen transition theorem.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.RelativeCanonical

local notation "R₀" => CommRingCat.of ℂ
local notation "S₀" => AlgebraicGeometry.Scheme.ringCatSheaf (Spec (CommRingCat.of ℂ))
local notation "Γ₀" => (moduleSpecΓFunctor (R := CommRingCat.of ℂ))

local instance rankPointComplexFiniteBiproducts :
    HasFiniteBiproducts (SheafOfModules.{0} S₀) :=
  HasFiniteBiproducts.of_hasFiniteProducts

local instance rankPointComplexTildePreservesFiniteCoproducts (n : ℕ) :
    PreservesColimitsOfShape (Discrete (Fin n)) (tilde.functor R₀) :=
  (tilde.adjunction (R := R₀)).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- The tilde/free comparison sends the original finitely supported basis
inclusion to the actual coproduct inclusion. -/
theorem tildeFinsupp_lsingle_hom (n : ℕ) (b : Fin n) :
    tilde.map
        (ModuleCat.ofHom
          (Finsupp.lsingle b : ℂ →ₗ[ℂ] (Fin n →₀ ℂ))) ≫
      (tildeFinsupp (R := R₀) (Fin n)).hom =
    Sigma.ι (fun _ : Fin n => SheafOfModules.unit S₀) b := by
  let H :
      IsColimit
        ((tilde.functor R₀).mapCocone
          (ModuleCat.finsuppCocone ℂ ℂ (Fin n))) :=
    isColimitOfPreserves (tilde.functor R₀)
      (ModuleCat.finsuppCoconeIsColimit ℂ ℂ (Fin n))
  let d :
      (Discrete.functor fun _ : Fin n => ModuleCat.of ℂ ℂ) ⋙
          tilde.functor R₀ ≅
        Discrete.functor fun _ : Fin n => SheafOfModules.unit S₀ :=
    Discrete.natIso (fun _ => tildeSelf (R := R₀))
  let P := (IsColimit.precomposeHomEquiv d.symm _).symm H
  have h :=
    IsColimit.comp_coconePointUniqueUpToIso_hom P
      (coproductIsCoproduct
        (fun _ : Fin n => SheafOfModules.unit S₀))
      (Discrete.mk b)
  change
    ((tildeSelf (R := R₀)).inv ≫
        tilde.map
          (ModuleCat.ofHom
            (Finsupp.lsingle b : ℂ →ₗ[ℂ] (Fin n →₀ ℂ)))) ≫
        (tildeFinsupp (R := R₀) (Fin n)).hom =
      Sigma.ι (fun _ : Fin n => SheafOfModules.unit S₀) b at h
  simpa [tildeSelf] using h

/-- The actual finite-free inclusions and projections have Kronecker entries. -/
theorem sigmaι_freeSheafProjection (n : ℕ) (b a : Fin n) :
    Sigma.ι (fun _ : Fin n => SheafOfModules.unit S₀) b ≫
        freeSheafProjection S₀ n a =
      if b = a then 𝟙 (SheafOfModules.unit S₀) else 0 := by
  classical
  let f : Fin n → SheafOfModules.{0} S₀ := fun _ => SheafOfModules.unit S₀
  have hι :
      Sigma.ι f b ≫
          ((biproduct.isColimit f).coconePointUniqueUpToIso
            (colimit.isColimit (Discrete.functor f))).inv =
        biproduct.ι f b :=
    IsColimit.comp_coconePointUniqueUpToIso_inv
      (biproduct.isColimit f) (colimit.isColimit (Discrete.functor f))
      (Discrete.mk b)
  have hπ :
      ((limit.isLimit (Discrete.functor f)).conePointUniqueUpToIso
          (biproduct.isLimit f)).inv ≫ Pi.π f a =
        biproduct.π f a :=
    IsLimit.conePointUniqueUpToIso_inv_comp
      (limit.isLimit (Discrete.functor f)) (biproduct.isLimit f)
      (Discrete.mk a)
  simp only [freeSheafProjection, biproductIso, Iso.trans_inv, Category.assoc]
  rw [hπ, ← Category.assoc, hι]
  by_cases h : b = a
  · subst b
    simp [f]
  · simp [h]

/-- The actual sheaf projection is tilde of the original Finsupp coordinate. -/
theorem tildeFinsupp_hom_projection (n : ℕ) (a : Fin n) :
    (tildeFinsupp (R := R₀) (Fin n)).hom ≫
        freeSheafProjection S₀ n a =
      tilde.map
        (ModuleCat.ofHom
          (Finsupp.lapply a : (Fin n →₀ ℂ) →ₗ[ℂ] ℂ)) := by
  classical
  let H :
      IsColimit
        ((tilde.functor R₀).mapCocone
          (ModuleCat.finsuppCocone ℂ ℂ (Fin n))) :=
    isColimitOfPreserves (tilde.functor R₀)
      (ModuleCat.finsuppCoconeIsColimit ℂ ℂ (Fin n))
  apply H.hom_ext
  rintro ⟨b⟩
  change
    tilde.map
        (ModuleCat.ofHom
          (Finsupp.lsingle b : ℂ →ₗ[ℂ] (Fin n →₀ ℂ))) ≫
        ((tildeFinsupp (R := R₀) (Fin n)).hom ≫
          freeSheafProjection S₀ n a) =
      tilde.map
        (ModuleCat.ofHom
          (Finsupp.lsingle b : ℂ →ₗ[ℂ] (Fin n →₀ ℂ))) ≫
        tilde.map
          (ModuleCat.ofHom
            (Finsupp.lapply a : (Fin n →₀ ℂ) →ₗ[ℂ] ℂ))
  rw [← Category.assoc, tildeFinsupp_lsingle_hom,
    sigmaι_freeSheafProjection, ← tilde.map_comp]
  by_cases h : b = a
  · subst b
    have hs :
        ModuleCat.ofHom
            (Finsupp.lsingle a : ℂ →ₗ[ℂ] (Fin n →₀ ℂ)) ≫
          ModuleCat.ofHom
            (Finsupp.lapply a : (Fin n →₀ ℂ) →ₗ[ℂ] ℂ) =
        𝟙 (ModuleCat.of ℂ ℂ) := by
      apply ModuleCat.hom_ext
      exact Finsupp.lapply_comp_lsingle_same a
    simp only [hs]
    exact (tilde.map_id (R := R₀) (M := ModuleCat.of ℂ ℂ)).symm
  · have hs :
        ModuleCat.ofHom
            (Finsupp.lsingle b : ℂ →ₗ[ℂ] (Fin n →₀ ℂ)) ≫
          ModuleCat.ofHom
            (Finsupp.lapply a : (Fin n →₀ ℂ) →ₗ[ℂ] ℂ) =
        0 := by
      apply ModuleCat.hom_ext
      exact Finsupp.lapply_comp_lsingle_of_ne a b (Ne.symm h)
    simp only [if_neg h, hs]
    exact (tilde.map_zero (R := R₀) (M := ModuleCat.of ℂ ℂ)
      (N := ModuleCat.of ℂ ℂ)).symm

/-- The independently defined actual point coordinates extract the original
categorical sheaf projections in the original scalar-unit coordinates. -/
theorem geometricComplexFreeFibreIso_projection (n : ℕ) (a : Fin n) :
    (geometricComplexFreeFibreIso n).hom ≫
        ModuleCat.ofHom
          (LinearMap.proj a : (Fin n → ℂ) →ₗ[ℂ] ℂ) =
      (Γ₀).map (freeSheafProjection S₀ n a) ≫
        geometricComplexUnitFibreIso.hom := by
  let q :
      ModuleCat.of ℂ (Fin n →₀ ℂ) ⟶ ModuleCat.of ℂ ℂ :=
    ModuleCat.ofHom
      (Finsupp.lapply a : (Fin n →₀ ℂ) →ₗ[ℂ] ℂ)
  have he :
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).toModuleIso.hom ≫
          ModuleCat.ofHom
            (LinearMap.proj a : (Fin n → ℂ) →ₗ[ℂ] ℂ) =
        q := by
    ext v
    rfl
  have hnat :
      (Γ₀).map (tilde.map q) ≫
          (tilde.toTildeΓNatIso (R := R₀)).inv.app
            (ModuleCat.of ℂ ℂ) =
        (tilde.toTildeΓNatIso (R := R₀)).inv.app
            (ModuleCat.of ℂ (Fin n →₀ ℂ)) ≫ q := by
    simpa using
      (tilde.toTildeΓNatIso (R := R₀)).inv.naturality q
  have hs :
      (tildeFinsupp (R := R₀) (Fin n)).inv ≫
          tilde.map q =
        freeSheafProjection S₀ n a := by
    rw [← tildeFinsupp_hom_projection n a]
    simp
  simp only [geometricComplexFreeFibreIso,
    geometricComplexUnitFibreIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [he, ← hnat, ← Functor.map_comp_assoc, hs]
  have hΓid :
      (Γ₀).map (𝟙 (tilde (R := R₀) (ModuleCat.of ℂ ℂ))) =
        𝟙 ((Γ₀).obj (tilde (R := R₀) (ModuleCat.of ℂ ℂ))) :=
    (Γ₀).map_id _
  simp only [tildeSelf, Iso.refl_inv, hΓid]
  exact congrArg
    (fun z : (Γ₀).obj (tilde (R := R₀) (ModuleCat.of ℂ ℂ)) ⟶
        ModuleCat.of ℂ ℂ =>
      (Γ₀).map (freeSheafProjection S₀ n a) ≫ z)
    (Category.id_comp
      ((tilde.toTildeΓNatIso (R := R₀)).inv.app (ModuleCat.of ℂ ℂ))).symm

end ArithCoh.RelativeCanonical
