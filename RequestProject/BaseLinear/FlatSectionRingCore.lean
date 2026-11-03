module

public import RequestProject.BaseLinear.SectionRingScalarCore
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
namespace ArithCoh

/-- A module which is flat over a Dedekind domain is torsion-free. -/
theorem isTorsionFree_of_flat_dedekind {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Flat R M] : Module.IsTorsionFree R M := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← IsDedekindDomain.flat_iff_torsion_eq_bot]
  infer_instance

/-- Torsion-freeness descends along injective linear maps. -/
theorem isTorsionFree_of_injective {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N] (g : M →ₗ[R] N)
    (hg : Function.Injective g) : Module.IsTorsionFree R M :=
  ⟨fun r hr a b hab => hg ((Module.IsTorsionFree.isSMulRegular hr)
    (by simp only [← map_smul]; exact congrArg g hab))⟩

end ArithCoh

namespace ArithCoh.Curves

/-! ### Torsion-freeness from flatness -/

section Flat

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- **Flatness gives flat section rings.** If `f : X → Spec R` is flat, `Γ(U, 𝒪_X)` is a flat
`R`-module (through `baseHom f`) for every affine open `U`. -/
theorem flat_ΓR_of_flat (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] {U : X.Opens}
    (hU : IsAffineOpen U) : Module.Flat R (ΓR (baseHom f) U) := by
  have hφ := f.flat_appLE (isAffineOpen_top _) hU (by simp)
  have e : baseSecHom (baseHom f) U = (f.appLE ⊤ U (by simp)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    ext r
    simp only [baseSecHom, baseHom, resO, RingHom.comp_apply, Scheme.Hom.appLE]
    rfl
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have := RingHom.Flat.comp hiso hφ
  rw [← e] at this
  exact this

/-- **Torsion-freeness from flatness** (over a Dedekind base). -/
theorem isTorsionFree_ΓR_of_flat [IsDedekindDomain R] (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    {U : X.Opens} (hU : IsAffineOpen U) : Module.IsTorsionFree R (ΓR (baseHom f) U) := by
  haveI := flat_ΓR_of_flat f hU
  exact isTorsionFree_of_flat_dedekind

end Flat

end ArithCoh.Curves
