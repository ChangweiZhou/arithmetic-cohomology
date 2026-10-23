module

public import RequestProject.PNSerreDuality.TwistSumLaurent
public import RequestProject.TwistGeneration.FiniteTwistResolution
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Finite free coordinates of actual S3B section terms

On any open contained in a standard chart, the actual finite twist-sum sections have finite
free coordinates. Their inverse is the sum of the genuine coproduct injections applied to
standard-chart frames. The specialization to each S3B term keeps the actual chosen twist sum.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-- The actual section map, retaining its coordinate-ring linear structure. -/
def s3bAffineSectionMap (V : (space R N).Opens)
    {M M' : (space R N).Modules} (f : M ⟶ M') :
    ModuleCat.of Γ(space R N, V) Γ(M, V) ⟶
      ModuleCat.of Γ(space R N, V) Γ(M', V) :=
  ModuleCat.ofHom
    { toFun := f.app V
      map_add' := map_add (f.app V).hom
      map_smul' := fun r x => f.app_smul r x }

@[simp] theorem s3bAffineSectionMap_apply (V : (space R N).Opens)
    {M M' : (space R N).Modules} (f : M ⟶ M') (x : Γ(M, V)) :
    s3bAffineSectionMap V f x = f.app V x := rfl

@[simp] theorem s3bAffineSectionMap_comp (V : (space R N).Opens)
    {M M' M'' : (space R N).Modules} (f : M ⟶ M') (g : M' ⟶ M'') :
    s3bAffineSectionMap V (f ≫ g) = s3bAffineSectionMap V f ≫ s3bAffineSectionMap V g := rfl

@[simp] theorem s3bAffineSectionMap_zero (V : (space R N).Opens)
    (M M' : (space R N).Modules) :
    s3bAffineSectionMap V (0 : M ⟶ M') = 0 := rfl

section Coordinates

variable {A : Type} [Fintype A] [DecidableEq A] (n : A → ℤ)
  (V : (space R N).Opens) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

/-- Project onto each actual twist summand, then use its standard-chart frame. -/
def twistSumSectionToCoordinates :
    Γ(twistSum R N n, V) →ₗ[Γ(space R N, V)] (A → Γ(space R N, V)) :=
  LinearMap.pi fun b => (twistCoord (n b) a ha).toLinearMap.comp
    (s3bAffineSectionMap V (twistSumπ R N n b)).hom

/-- Reconstruct a section using the actual coproduct injections and chart frames. -/
def twistSumSectionFromCoordinates :
    (A → Γ(space R N, V)) →ₗ[Γ(space R N, V)] Γ(twistSum R N n, V) :=
  ∑ b, (s3bAffineSectionMap V (twistSumι R N n b)).hom.comp
    ((twistCoord (n b) a ha).symm.toLinearMap.comp (LinearMap.proj b))

lemma twistSumSectionFromTo (x : Γ(twistSum R N n, V)) :
    twistSumSectionFromCoordinates n V a ha (twistSumSectionToCoordinates n V a ha x) = x := by
  simp only [twistSumSectionFromCoordinates, LinearMap.sum_apply, LinearMap.comp_apply,
    twistSumSectionToCoordinates, LinearMap.pi_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (twistSum_app_decomp n V x).symm

lemma twistSumSectionToFrom (y : A → Γ(space R N, V)) :
    twistSumSectionToCoordinates n V a ha (twistSumSectionFromCoordinates n V a ha y) = y := by
  funext b
  change twistCoord (n b) a ha
    ((twistSumπ R N n b).app V (twistSumSectionFromCoordinates n V a ha y)) = y b
  apply (twistCoord (n b) a ha).eq_symm_apply.mp
  simp only [twistSumSectionFromCoordinates, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum]
  rw [Finset.sum_eq_single b]
  · change (twistSumι R N n b ≫ twistSumπ R N n b).app V _ = _
    rw [twistSumι_π_self]
    rfl
  · intro c _ hcb
    change (twistSumι R N n c ≫ twistSumπ R N n b).app V _ = 0
    rw [twistSumι_π_ne n hcb]
    rfl
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- Finite free coordinates for the sections of an actual finite twist sum. -/
def twistSumSectionEquiv :
    Γ(twistSum R N n, V) ≃ₗ[Γ(space R N, V)] (A → Γ(space R N, V)) :=
  LinearEquiv.ofLinear (twistSumSectionToCoordinates n V a ha)
    (twistSumSectionFromCoordinates n V a ha)
    (LinearMap.ext (fun y => twistSumSectionToFrom n V a ha y))
    (LinearMap.ext (fun x => twistSumSectionFromTo n V a ha x))

@[simp] theorem twistSumSectionEquiv_apply (x : Γ(twistSum R N n, V)) (b : A) :
    twistSumSectionEquiv n V a ha x b =
      twistCoord (n b) a ha ((twistSumπ R N n b).app V x) := rfl

theorem twistSumSectionEquiv_symm_apply (y : A → Γ(space R N, V)) :
    (twistSumSectionEquiv n V a ha).symm y =
      ∑ b, (twistSumι R N n b).app V ((twistCoord (n b) a ha).symm (y b)) := by
  simp only [twistSumSectionEquiv, LinearEquiv.ofLinear_symm_apply,
    twistSumSectionFromCoordinates, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rfl

/-- A standard coordinate basis vector is the corresponding actual framed summand. -/
theorem twistSumSectionEquiv_symm_single (b : A) (r : Γ(space R N, V)) :
    (twistSumSectionEquiv n V a ha).symm (Pi.single b r) =
      (twistSumι R N n b).app V ((twistCoord (n b) a ha).symm r) := by
  rw [twistSumSectionEquiv_symm_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [hcb]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end Coordinates

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- Coordinates of each literal S3B term, with no change of resolution. -/
def s3bAffineSectionTermCoordinates (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ) :
    Γ(resolutionTerm R N F m, V) ≃ₗ[Γ(space R N, V)]
      (Fin (resolutionPresentation R N F m).rank → Γ(space R N, V)) :=
  twistSumSectionEquiv
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      -((resolutionPresentation R N F m).degree : ℤ)) V a ha

theorem s3bAffineSectionTerm_projective (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ) :
    Projective (ModuleCat.of Γ(space R N, V) Γ(resolutionTerm R N F m, V)) := by
  exact ModuleCat.projective_of_free
    ((Pi.basisFun Γ(space R N, V) (Fin (resolutionPresentation R N F m).rank)).map
      (s3bAffineSectionTermCoordinates R N F V a ha m).symm)

end ArithCoh.PNSerre
