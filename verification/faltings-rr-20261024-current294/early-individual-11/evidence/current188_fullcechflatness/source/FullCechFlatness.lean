module

public import RequestProject.PNCohomology.SheafStandardSystemCore
public import RequestProject.PNSerreDuality.SheafCechComplex
public import RequestProject.PNSerreDuality.ConcentratedTerms
public import RequestProject.BaseLinear.OKModelRestrictionCompatible
public import Mathlib.RingTheory.Flat.Basic

/-!
# Flatness of the actual full Čech terms

For a line bundle on a flat separated scheme over the affine base, the sections
on nonempty affine intersections are flat over the base. Hence all terms of
the full finite Čech complex are flat. No cohomology group is assumed flat.
-/

@[expose] public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- A genuine local frame, with the canonical base-ring action on both sides. -/
def sectionFrameLinearEquiv (φ : R →+* Γ(X, ⊤)) {F : X.Modules}
    {U : X.Opens} (t : ModuleTrivialOn F U) :
    RSec (baseAction φ F) U ≃ₗ[R] ΓR φ U :=
  { (t.e U le_rfl).toAddEquiv with
    map_smul' := fun r x => by
      change t.e U le_rfl ((baseAct φ F r).val.app (op U) x) =
        baseSec φ U r * t.e U le_rfl x
      rw [baseAct_app, LinearEquiv.map_smul, smul_eq_mul] }

/-- Flatness on one actual trivializing affine open is a consequence of the
flat structure morphism, not an extra cohomological hypothesis. -/
theorem sectionModule_flat (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    {F : X.Modules} {U : X.Opens} (hU : IsAffineOpen U) (t : ModuleTrivialOn F U) :
    Module.Flat R (RSec (baseAction (baseHom f) F) U) := by
  haveI := flat_ΓR_of_flat f hU
  exact Module.Flat.of_linearEquiv (sectionFrameLinearEquiv (baseHom f) t)

/-- Every nonempty finite intersection from an actual affine cover is affine. -/
theorem affineCover_intersection_isAffine [X.IsSeparated] (𝔘 : FiniteAffineCover X)
    (I : Finset 𝔘.ι) (hI : I.Nonempty) : IsAffineOpen (I.inf 𝔘.U) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i I hi ih =>
    rw [Finset.inf_insert]
    by_cases h : I.Nonempty
    · exact isAffineOpen_inf_of_isSeparated (𝔘.isAffine i) (ih h)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simpa using 𝔘.isAffine i

variable (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules)
  (𝔘 : FiniteAffineCover X) [LinearOrder 𝔘.ι]

/-- The full finite system on the supplied affine atlas. -/
abbrev atlasCechSystem :=
  baseCechSystem (baseAction (baseHom f) F) (stdSys (⊤ : X.Opens) 𝔘.U)

/-- The complete cochain complex on the atlas, without truncation in degree one. -/
def fullAtlasCechComplex : CochainComplex (ModuleCat.{u} R) ℕ :=
  sheafCechComplex (baseAction (baseHom f) F) (stdSys (⊤ : X.Opens) 𝔘.U)

variable [Flat f] [X.IsSeparated] (A : LineBundleAtlas F 𝔘)

include A

/-- A nonempty intersection carries a restricted actual line-bundle frame. -/
theorem atlasSection_flat (I : Finset 𝔘.ι) (hI : I.Nonempty) :
    Module.Flat R ((atlasCechSystem f F 𝔘).M I) := by
  obtain ⟨i, hi⟩ := hI
  have ha : IsAffineOpen ((stdSys (⊤ : X.Opens) 𝔘.U).O I) := by
    simpa [stdSys_O] using affineCover_intersection_isAffine 𝔘 I ⟨i, hi⟩
  exact sectionModule_flat f ha ((A i).mono (stdSys_le _ _ hi))

/-- Finite products of the actual flat intersection modules are flat. -/
theorem fullAtlasCechTerm_flat (q : ℕ) :
    Module.Flat R (concentratedCochains (atlasCechSystem f F 𝔘) (q + 1)) := by
  classical
  letI : Fintype 𝔘.ι := Fintype.ofFinite 𝔘.ι
  letI : ∀ I : {I : Finset 𝔘.ι // I.card = q + 1},
      Module.Flat R ((atlasCechSystem f F 𝔘).M I.val) :=
    fun I => atlasSection_flat f F 𝔘 A I.val
      (Finset.card_pos.mp (by rw [I.property]; omega))
  letI : Module.Flat R (∀ I : {I : Finset 𝔘.ι // I.card = q + 1},
      (atlasCechSystem f F 𝔘).M I.val) :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := R)).symm
  exact Module.Flat.of_linearEquiv (concentratedCochainsEquiv (atlasCechSystem f F 𝔘) (q + 1))

/-- This is termwise flatness of the full complex itself. It does not state
that the cohomology is flat or that higher cohomology vanishes. -/
theorem fullAtlasCechComplex_term_flat (q : ℕ) :
    Module.Flat R ((fullAtlasCechComplex f F 𝔘).X q) :=
  fullAtlasCechTerm_flat f F 𝔘 A q

end ArithCoh.SerreLambda
