import RequestProject.Deligne.CurveCoherence
import RequestProject.Deligne.Noether.CechCoverRings

/-! # Zariski connectedness, scheme side (G3, G4): cocycles of `𝒪_X` on an affine cover

For `L = 𝒪_X` (`SheafOfModules.unit`) with its tautological frames `unitFrame`:

* `cechRingD0_eq_neg_coordD0`: the section-ring differential `cechRingD0` of
  `CechCoverRings` is minus the repo's coordinate differential (transition functions `1`).
* (G3) `cechO1Z`: the coordinate cocycles; `cechO1Z_saturated`: they are `π`-saturated when the
  triple-overlap rings have no `π`-torsion; `cechO1Z_saturated_of_flat`: this holds when `X` is
  flat over a domain `R` and separated.
* (G4) `cechO1Z_quot_equiv`: `Z / d(C⁰) ≃ H¹` of the actual `R`-linear Čech complex
  `cechComplexR`; `cechO1Z_quot_noetherian`: for `X ⊂ ℙᴺ_R` closed, `R` Noetherian, it is a
  Noetherian `R`-module (`cech_H1_finite`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Curves ArithCoh.Geom
  ArithCoh.SheafCoh

namespace ArithCoh.Deligne.Noether

universe u

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- The tautological local frame of `𝒪_X` on any open. -/
def unitFrame (U : X.Opens) : ModuleTrivialOn (SheafOfModules.unit X.ringCatSheaf) U where
  e _ _ := LinearEquiv.refl _ _
  res _ _ _ _ _ := rfl

variable {ι : Type u} (W : ι → X.Opens)

/-- The transition cocycle of the tautological frames of `𝒪_X`. -/
abbrev unitCocycle : TransitionCocycle W := transitionCocycle (fun i => unitFrame (W i))

theorem unitCocycle_g (i j : ι) : (unitCocycle W).g i j = 1 := rfl

theorem cechRingD0_eq_neg_coordD0 (s : ∀ i, ΓR φ (W i)) :
    cechRingD0 (coverRestrL φ W) (coverRestrR φ W) s = -((unitCocycle W).coordD0R φ s) := by
  funext i j
  change resO inf_le_left (s i) - resO inf_le_right (s j) =
    -((unitCocycle W).g i j * resO inf_le_right (s j) - resO inf_le_left (s i))
  rw [unitCocycle_g, one_mul, neg_sub]

/-- (G3) The coordinate `1`-cocycles of `𝒪_X`. -/
abbrev cechO1Z : Submodule R (∀ i j, ΓR φ (W i ⊓ W j)) := (unitCocycle W).coordZ1R φ

theorem cechRingD0_mem (s : ∀ i, ΓR φ (W i)) :
    cechRingD0 (coverRestrL φ W) (coverRestrR φ W) s ∈ cechO1Z φ W := by
  rw [cechRingD0_eq_neg_coordD0]
  exact neg_mem ((unitCocycle W).coordD1_coordD0 s)

/-- **(G3) The cocycles are `π`-saturated** when the triple-overlap rings have no `π`-torsion. -/
theorem cechO1Z_saturated (π : R)
    (htf : ∀ (i j k : ι) (n : ℕ) (x : ΓR φ (W i ⊓ W j ⊓ W k)), π ^ n • x = 0 → x = 0)
    (n : ℕ) (t : ∀ i j, ΓR φ (W i ⊓ W j)) (ht : π ^ n • t ∈ cechO1Z φ W) : t ∈ cechO1Z φ W := by
  rw [LinearMap.mem_ker] at ht ⊢
  rw [map_smul] at ht
  funext i j k
  exact htf i j k n _ (congrFun (congrFun (congrFun ht i) j) k)

/-- (G3) For `X` separated and flat over a domain `R`, and `π ≠ 0`, the triple overlaps of an
affine cover have no `π`-torsion. -/
theorem cechO1Z_saturated_of_flat [IsDomain R] [X.IsSeparated] (f : X ⟶ Spec (CommRingCat.of R))
    [Flat f] (𝔘 : FiniteAffineCover X) {π : R} (hπ : π ≠ 0) (n : ℕ)
    (t : ∀ i j, ΓR (baseHom f) (𝔘.U i ⊓ 𝔘.U j)) (ht : π ^ n • t ∈ cechO1Z (baseHom f) 𝔘.U) :
    t ∈ cechO1Z (baseHom f) 𝔘.U := by
  refine cechO1Z_saturated (baseHom f) 𝔘.U π (fun i j k m x hx => ?_) n t ht
  haveI := flat_ΓR_of_flat f (𝔘.isAffine_inf₃ i j k)
  have hm : π ^ m ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hπ)
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors hm (show π ^ m • x = π ^ m • (0 : ΓR (baseHom f) (𝔘.U i ⊓ 𝔘.U j ⊓ 𝔘.U k)) by
    rw [hx, smul_zero])

/-! ### (G4) `H¹` -/

/-- The section-ring differential with values in the cocycles. -/
abbrev cechO1D (s : ∀ i, ΓR φ (W i)) : cechO1Z φ W := ⟨_, cechRingD0_mem φ W s⟩

/-- `cechRingD0` as a linear map into the cocycles. -/
abbrev cechO1DL : (∀ i, ΓR φ (W i)) →ₗ[R] cechO1Z φ W :=
  (cechRingD0 (coverRestrL φ W) (coverRestrR φ W)).codRestrict _ (cechRingD0_mem φ W)

variable {W}

theorem mem_RZ1_iff_frame (c : RC1 (baseAction φ (SheafOfModules.unit X.ringCatSheaf)) W) :
    c ∈ RZ1 (baseAction φ (SheafOfModules.unit X.ringCatSheaf)) W ↔
      frameC1R φ (fun i => unitFrame (W i)) c ∈ cechO1Z φ W := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change cechD1 _ W c = 0 ↔ (unitCocycle W).coordD1 (frameC1 (fun i => unitFrame (W i)) c) = 0
  rw [← frameC2_cechD1, AddEquiv.map_eq_zero_iff]

/-- The frames identify the actual cocycles of `𝒪_X` with `cechO1Z`. -/
def cechO1Z_equiv :
    RZ1 (baseAction φ (SheafOfModules.unit X.ringCatSheaf)) W ≃ₗ[R] cechO1Z φ W :=
  LinearEquiv.ofSubmodules (frameC1R φ (fun i => unitFrame (W i))) _ _ (by
    ext x
    rw [Submodule.mem_map_equiv, mem_RZ1_iff_frame, LinearEquiv.apply_symm_apply])

theorem cechO1Z_equiv_comp :
    (cechO1Z_equiv φ).toLinearMap ∘ₗ
        cechD0ZR (baseAction φ (SheafOfModules.unit X.ringCatSheaf)) W =
      -(cechO1DL φ W ∘ₗ (frameC0R φ (fun i => unitFrame (W i))).toLinearMap) := by
  ext b i j
  change frameC1R φ (fun i => unitFrame (W i)) (cechD0R _ W b) i j =
    -(cechRingD0 (coverRestrL φ W) (coverRestrR φ W) (frameC0R φ (fun i => unitFrame (W i)) b) i j)
  rw [frameC1R_cechD0R, cechRingD0_eq_neg_coordD0]
  simp only [Pi.neg_apply, neg_neg]

/-- **(G4) `Z / d(C⁰)` is `H¹` of the actual `R`-linear Čech complex of `𝒪_X`.** -/
def cechO1Z_quot_equiv (𝔘 : FiniteAffineCover X) :
    TwoTermH1 (cechComplexR φ (SheafOfModules.unit X.ringCatSheaf) 𝔘) ≃ₗ[R]
      (cechO1Z φ 𝔘.U ⧸ LinearMap.range (cechO1DL φ 𝔘.U)) :=
  Submodule.Quotient.equiv _ _ (cechO1Z_equiv φ) (by
    rw [← LinearMap.range_comp, cechO1Z_equiv_comp, LinearMap.range_neg,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)])

end ArithCoh.Deligne.Noether

namespace ArithCoh.Deligne.Noether

open ArithCoh.Projective ArithCoh.ProjectiveFiniteness

/-- **(G4) `H¹` is Noetherian** for `X ⊂ ℙᴺ_R` closed, `R` Noetherian. -/
theorem cechO1Z_quot_noetherian {R : Type} [CommRing R] [IsNoetherianRing R] {N : ℕ}
    {X : Scheme.{0}} [X.IsSeparated] (i : X ⟶ space R N) [IsClosedImmersion i]
    (𝔘 : FiniteAffineCover X) :
    IsNoetherian R (cechO1Z (baseHom (i ≫ structureMap R N)) 𝔘.U ⧸
      LinearMap.range (cechO1DL (baseHom (i ≫ structureMap R N)) 𝔘.U)) := by
  haveI := cech_H1_finite i (L := SheafOfModules.unit X.ringCatSheaf) (𝔘 := 𝔘)
    (fun j => unitFrame (𝔘.U j))
  exact isNoetherian_of_linearEquiv (cechO1Z_quot_equiv _ 𝔘)

end ArithCoh.Deligne.Noether
