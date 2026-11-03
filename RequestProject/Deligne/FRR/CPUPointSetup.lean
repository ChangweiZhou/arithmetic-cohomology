import RequestProject.Deligne.FRR.CPUPointEval
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # M5b-CPU (7): structure maps on affine opens of a base-change square (worker wF3)

`f : X ⟶ Spec R`, `ι : X' ⟶ X`, `p : X' ⟶ Spec Ω` with `ι ≫ f = p ≫ Spec(ρ)` for `ρ : R →+* Ω`.
* `frrCPUBaseMap f V : R →+* Γ(X, V)` and `frrCPUScalarMap p O : Ω →+* Γ(X', O)` (FRR's
  `affineSectionScalarMap`); `frrCPUBaseMap_spec`: `Spec (R → Γ(X, V)) = (V → X → Spec R)`;
  `frrCPUBaseMap_finiteType` for `f` locally of finite type.
* `frrCPU_square_sections`: `ι^♯ (r|_V) = ρ(r)|_{ι⁻¹ V}`.
* `frrCPU_point_scalar`: for `y : Spec Ω ⟶ X'` with `y ≫ p = 𝟙`, evaluation at `y` of the scalar
  `c|_O` is `c`.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing

namespace ArithCoh.Deligne.FRR
universe u
variable {R Ω : Type u} [CommRing R] [Field Ω] {X X' : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) (pX : X' ⟶ Spec (CommRingCat.of Ω))

/-- The constants `R → Γ(X, V)`. -/
abbrev frrCPUBaseMap (V : X.Opens) : R →+* Γ(X, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ V (by simp)).hom

/-- The scalars `Ω → Γ(X', O)` (FRR's `affineSectionScalarMap`). -/
abbrev frrCPUScalarMap (O : X'.Opens) : Ω →+* Γ(X', O) :=
  ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ pX.appLE ⊤ O (by simp)).hom

theorem frrCPUBaseMap_spec {V : X.Opens} (hV : IsAffineOpen V) :
    Spec.map (CommRingCat.ofHom (frrCPUBaseMap f V)) = hV.fromSpec ≫ f := by
  rw [CommRingCat.ofHom_hom, Spec.map_comp]
  simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
    IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of R))) hV
      (by simp)

theorem frrCPUBaseMap_finiteType [LocallyOfFiniteType f] {V : X.Opens} (hV : IsAffineOpen V) :
    (frrCPUBaseMap f V).FiniteType := by
  have h := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (by simp)
  exact h.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2)

theorem frrCPU_appLE_eq_of_eq {Y Z : Scheme.{u}} {g g' : Y ⟶ Z} (h : g = g') (U : Z.Opens)
    (V : Y.Opens) (e : V ≤ g ⁻¹ᵁ U) : g.appLE U V e = g'.appLE U V (h ▸ e) := by
  subst h; rfl

theorem frrCPU_square_sections (ι : X' ⟶ X) (ρ : R →+* Ω)
    (hsq : ι ≫ f = pX ≫ Spec.map (CommRingCat.ofHom ρ)) (V : X.Opens) (r : R) :
    (ι.app V).hom (frrCPUBaseMap f V r) = frrCPUScalarMap pX (ι ⁻¹ᵁ V) (ρ r) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ V (by simp) ≫ ι.app V =
      CommRingCat.ofHom ρ ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫
        pX.appLE ⊤ (ι ⁻¹ᵁ V) (by simp) := by
    rw [ι.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, frrCPU_appLE_eq_of_eq hsq,
      Scheme.Hom.comp_appLE, ← Category.assoc, ← Scheme.Hom.appTop,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rfl
  exact congrArg (fun φ => φ.hom r) h

theorem frrCPU_point_scalar (y : Spec (CommRingCat.of Ω) ⟶ X') (hy : y ≫ pX = 𝟙 _)
    (O : X'.Opens) (hO : y (closedPoint (CommRingCat.of Ω)) ∈ O) (c : Ω) :
    (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom
      (y.appLE O ⊤ (frrCPU_preimage_eq_top y hO) (frrCPUScalarMap pX O c)) = c := by
  have h : ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ pX.appLE ⊤ O (by simp)) ≫
      y.appLE O ⊤ (frrCPU_preimage_eq_top y hO) ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom = 𝟙 _ := by
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE_assoc, frrCPU_appLE_eq_of_eq hy]
    simp [Scheme.Hom.appLE]
  exact congrArg (fun φ => φ.hom c) h

end ArithCoh.Deligne.FRR
