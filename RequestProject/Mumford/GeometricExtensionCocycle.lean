module

public import RequestProject.Mumford.KProjectiveCocycleLift
public import Mathlib.Algebra.Homology.HomologySequence

/-! The actual connecting cocycle and its correction for a geometric short exact sequence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

namespace ArithCoh.Mumford.GeometricExtensionCocycle

variable {R : Type} [CommRing R]
  (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)) (hS : S.ShortExact)
  {Q : CochainComplex (ModuleCat.{0} R) ℤ}

local instance firstMono : Mono S.f := hS.mono_f
local instance secondEpi : Epi S.g := hS.epi_g
local instance firstTermMono (n : ℤ) : Mono (S.f.f n) := by
  letI := hS.mono_f
  infer_instance
local instance secondTermEpi (n : ℤ) : Epi (S.g.f n) := by
  letI := hS.epi_g
  infer_instance

include hS

theorem postcomp_injective (n : ℤ) : Function.Injective
    (fun z : Cochain Q S.X₁ n => z.comp (Cochain.ofHom S.f) (add_zero n)) := by
  intro z w h
  apply Cochain.ext
  intro p q hpq
  letI := firstTermMono S hS q
  apply (cancel_mono (S.f.f q)).mp
  simpa only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v] using
    Cochain.congr_v h p q hpq

variable [∀ n : ℤ, CategoryTheory.Projective (Q.X n)] (b : Q ⟶ S.X₃)

/-- A genuine graded lift supplied by the projectivity of the finite model's terms. -/
def gradedLift : Cochain Q S.X₂ 0 :=
  Cochain.ofHoms (fun n => by
    letI := secondTermEpi S hS n
    exact CategoryTheory.Projective.factorThru (b.f n) (S.g.f n))

theorem gradedLift_projection :
    (gradedLift S hS b).comp (Cochain.ofHom S.g) (add_zero 0) = Cochain.ofHom b := by
  apply Cochain.ext₀
  intro p
  letI := secondTermEpi S hS p
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, gradedLift,
    Cochain.ofHoms_v, CategoryTheory.Projective.factorThru_comp]

theorem defect_projection :
    (δ 0 1 (gradedLift S hS b)).comp (Cochain.ofHom S.g) (add_zero 1) = 0 := by
  rw [← δ_comp_ofHom, gradedLift_projection, δ_ofHom]

def connectingCochain : Cochain Q S.X₁ 1 := Cochain.mk (fun p q hpq =>
  letI : Mono (S.map (eval (ModuleCat R) (ComplexShape.up ℤ) q)).f := firstTermMono S hS q
  (hS.exact.map (eval (ModuleCat R) (ComplexShape.up ℤ) q)).lift
    ((δ 0 1 (gradedLift S hS b)).v p q hpq) (by
      have h := Cochain.congr_v (defect_projection S hS b) p q hpq
      simpa only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.zero_v] using h))

theorem connectingCochain_inclusion :
    (connectingCochain S hS b).comp (Cochain.ofHom S.f) (add_zero 1) =
      δ 0 1 (gradedLift S hS b) := by
  apply Cochain.ext
  intro p q hpq
  letI : Mono (S.map (eval (ModuleCat R) (ComplexShape.up ℤ) q)).f := firstTermMono S hS q
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, connectingCochain,
    Cochain.mk_v]
  exact ShortComplex.Exact.lift_f _ _ _

theorem connectingCochain_closed : δ 1 2 (connectingCochain S hS b) = 0 := by
  apply postcomp_injective S hS 2
  dsimp only
  rw [← δ_comp_ofHom, connectingCochain_inclusion, δ_δ, Cochain.zero_comp]

/-- The connecting cocycle is constructed from the original exact row. -/
def connectingCocycle : Cocycle Q S.X₁ 1 :=
  Cocycle.mk (connectingCochain S hS b) 2 rfl (connectingCochain_closed S hS b)

variable {P : CochainComplex (ModuleCat.{0} R) ℤ}
  (a : P ⟶ S.X₁) [QuasiIso a] [Q.IsKProjective]

/-- An actual finite connecting cocycle and an original-target cochain lift,
whose differential is exactly the image of that finite connecting cocycle. -/
theorem exists_correctedLift :
    ∃ (τ : Cocycle Q P 1) (β : Cochain Q S.X₂ 0),
      β.comp (Cochain.ofHom S.g) (add_zero 0) = Cochain.ofHom b ∧
      δ 0 1 β = (τ.postcomp (a ≫ S.f) : Cochain Q S.X₂ 1) := by
  obtain ⟨τ, h, hh⟩ := KProjectiveCocycleLift.exists_extensionCocycleLift a
    (connectingCocycle S hS b)
  refine ⟨τ, gradedLift S hS b - h.comp (Cochain.ofHom S.f) (add_zero 0), ?_, ?_⟩
  · rw [Cochain.sub_comp, gradedLift_projection]
    have hz : (h.comp (Cochain.ofHom S.f) (add_zero 0)).comp
        (Cochain.ofHom S.g) (add_zero 0) = 0 := by
      apply Cochain.ext₀
      intro p
      simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Category.assoc,
        ← HomologicalComplex.comp_f, S.zero, HomologicalComplex.zero_f_apply, comp_zero,
        Cochain.zero_v]
    rw [hz, sub_zero]
  · rw [δ_sub, δ_comp_ofHom, hh]
    change δ 0 1 (gradedLift S hS b) -
      ((connectingCochain S hS b - (τ.postcomp a : Cochain Q S.X₁ 1)).comp
        (Cochain.ofHom S.f) (add_zero 1)) = _
    rw [Cochain.sub_comp, connectingCochain_inclusion, sub_sub_cancel]
    apply Cochain.ext
    intro p q hpq
    simp [Cocycle.postcomp]

end ArithCoh.Mumford.GeometricExtensionCocycle
