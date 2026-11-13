module

public import RequestProject.Vasiu.IdealSheafModuleSections
public import RequestProject.Reuse.AnthropicModuleFrames
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

/-! # Regular affine ideal equations give actual module-sheaf frames

Multiplication by a regular generator gives a basis of the literal affine
ideal. Flatness of affine restriction preserves regularity, and the actual
kernel-sheaf section comparison transports these bases on every affine
subopen. Sheaf gluing then gives a frame on all subopens.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry nonZeroDivisors

namespace VasiuICM

/-- Multiplication by a regular generator identifies the ring with its ideal. -/
def regularPrincipalIdealEquiv {C : Type u} [CommRing C]
    (I : Ideal C) {t : C} (ht : t ∈ nonZeroDivisors C)
    (hI : I = Ideal.span {t}) : C ≃ₗ[C] I := by
  let f : C →ₗ[C] I :=
    { toFun := fun a => ⟨a * t, by
        rw [hI]
        exact Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (add_mul a b t)
      map_smul' := fun a b => Subtype.ext (mul_assoc a b t) }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have hmul : a * t = b * t := congrArg Subtype.val hab
    apply sub_eq_zero.mp
    exact (mem_nonZeroDivisors_iff_right.mp ht) (a - b)
      (by rw [sub_mul, hmul, sub_self])
  · intro x
    have hx : (x : C) ∈ Ideal.span {t} := hI ▸ x.property
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨a, Subtype.ext ha⟩

@[simp]
theorem regularPrincipalIdealEquiv_coe {C : Type u} [CommRing C]
    (I : Ideal C) {t : C} (ht : t ∈ nonZeroDivisors C)
    (hI : I = Ideal.span {t}) (a : C) :
    (regularPrincipalIdealEquiv I ht hI a : C) = a * t := rfl

/-- An affine restriction preserves regular elements because it is flat. -/
theorem affineRestriction_mem_nonZeroDivisors {X : Scheme.{u}}
    (U W : X.affineOpens) (hWU : W.1 ≤ U.1)
    {t : Γ(X, U.1)} (ht : t ∈ nonZeroDivisors Γ(X, U.1)) :
    (X.presheaf.map (homOfLE hWU).op).hom t ∈ nonZeroDivisors Γ(X, W.1) := by
  let ρ := (X.presheaf.map (homOfLE hWU).op).hom
  letI := ρ.toAlgebra
  have hflat : ρ.Flat := by
    simpa [ρ, Scheme.Hom.appLE, Scheme.Hom.id_app] using
      (Scheme.Hom.flat_appLE (𝟙 X) U.2 W.2
        (show W.1 ≤ (𝟙 X) ⁻¹ᵁ U.1 by simpa using hWU))
  letI : Module.Flat Γ(X, U.1) Γ(X, W.1) := hflat
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := Γ(X, W.1)) ht
  refine mem_nonZeroDivisors_iff_right.mpr fun a ha => hreg ?_
  change ρ t * a = ρ t * 0
  simpa [mul_comm] using ha

end VasiuICM

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The kernel-sheaf section whose actual image is the given ideal equation. -/
def regularEquationSection (U : X.affineOpens) (t : Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {t}) : Γ(I.toModules, U.1) :=
  (I.toModulesSectionsEquiv U).symm
    ⟨t, by rw [hI]; exact Ideal.mem_span_singleton_self t⟩

@[simp]
theorem toModulesι_regularEquationSection (U : X.affineOpens)
    (t : Γ(X, U.1)) (hI : I.ideal U = Ideal.span {t}) :
    Scheme.Modules.Hom.app I.toModulesι U.1 (I.regularEquationSection U t hI) = t := by
  rw [← I.toModulesSectionsEquiv_coe]
  simp [regularEquationSection]

/-- Inclusion of the kernel sheaf commutes with actual section restriction. -/
theorem toModulesι_app_restrict {U W : X.Opens} (hWU : W ≤ U)
    (s : Γ(I.toModules, U)) :
    Scheme.Modules.Hom.app I.toModulesι W
        (I.toModules.presheaf.map (homOfLE hWU).op s) =
      X.presheaf.map (homOfLE hWU).op
        (Scheme.Modules.Hom.app I.toModulesι U s) := by
  exact ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf I.toModulesι).naturality (homOfLE hWU).op) s

/-- The basis supplied by a regular equation, in actual kernel-sheaf sections. -/
def regularEquationSectionsEquiv (U : X.affineOpens) {t : Γ(X, U.1)}
    (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {t}) :
    Γ(X, U.1) ≃ₗ[Γ(X, U.1)] Γ(I.toModules, U.1) :=
  (VasiuICM.regularPrincipalIdealEquiv (I.ideal U) ht hI).trans
    (I.toModulesSectionsEquiv U).symm

@[simp]
theorem regularEquationSectionsEquiv_one (U : X.affineOpens) {t : Γ(X, U.1)}
    (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {t}) :
    I.regularEquationSectionsEquiv U ht hI 1 = I.regularEquationSection U t hI := by
  apply (I.toModulesSectionsEquiv U).injective
  apply Subtype.ext
  simp [regularEquationSectionsEquiv, regularEquationSection]

/-- A regular affine ideal equation produces a frame on every subopen;
no local frame of the actual module sheaf is assumed. -/
theorem isFrameOn_regularEquationSection (U : X.affineOpens) {t : Γ(X, U.1)}
    (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {t}) :
    Scheme.Modules.IsFrameOn (I.regularEquationSection U t hI) U.1 := by
  apply Scheme.Modules.isFrameOn_of_forall_exists_basis_one I.toModules
    (fun _ : Fin 1 => I.regularEquationSection U t hI)
  intro W hWU hW
  let W' : X.affineOpens := ⟨W, hW⟩
  let ρ := (X.presheaf.map (homOfLE hWU).op).hom
  have htW : ρ t ∈ nonZeroDivisors Γ(X, W) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors U W' hWU ht
  have hIW : I.ideal W' = Ideal.span {ρ t} := by
    rw [← I.map_ideal (U := W') (V := U) hWU, hI,
      Ideal.map_span, Set.image_singleton]
    rfl
  let e := I.regularEquationSectionsEquiv W' htW hIW
  refine ⟨(Module.Basis.singleton (Fin 1) Γ(X, W)).map e, ?_⟩
  intro i
  simp only [Module.Basis.map_apply, Module.Basis.singleton_apply]
  apply (I.toModulesSectionsEquiv W').injective
  apply Subtype.ext
  rw [I.toModulesSectionsEquiv_coe, I.toModulesSectionsEquiv_coe]
  change Scheme.Modules.Hom.app I.toModulesι W'.1
      (I.regularEquationSectionsEquiv W' htW hIW 1) = _
  rw [I.regularEquationSectionsEquiv_one]
  calc
    _ = ρ t := I.toModulesι_regularEquationSection W' (ρ t) hIW
    _ = _ := by
      symm
      exact (I.toModulesι_app_restrict hWU
        (I.regularEquationSection U t hI)).trans
          (congrArg (fun s => X.presheaf.map (homOfLE hWU).op s)
            (I.toModulesι_regularEquationSection U t hI))

end AlgebraicGeometry.Scheme.IdealSheafData

-- (moved out of module) #print axioms VasiuICM.regularPrincipalIdealEquiv
-- (moved out of module) #print axioms VasiuICM.affineRestriction_mem_nonZeroDivisors
-- (moved out of module) #print axioms AlgebraicGeometry.Scheme.IdealSheafData.isFrameOn_regularEquationSection
