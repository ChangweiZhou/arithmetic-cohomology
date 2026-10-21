import Lean.Util.CollectAxioms
import RequestProject.PNCohomology.CechFreeResolutionCore
import RequestProject.PNCohomology.SheafCechAugmentationCore
import RequestProject.Curves.ModuleAbSheaf
import RequestProject.TwistGeneration.KernelSequences
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Private RR endpoint fragment. Not yet checked. The cochains and their
boundary below are actual maps from the original free Čech resolution.
No trace comparison, perfect pairing, or residue scalar is a hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.CechRes
namespace ArithCoh.Faltings.RRSupportedProduct

variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
  (O : OpenSys X.toTopCat ι) (L : X.Modules)

/-- The product of the two actual chosen local lifts, as a sheaf morphism. -/
def productLift
    (a : ∀ I : Idx ι 1, Γ(X, O.O I.1))
    (v : ∀ I : Idx ι 1, Γ(L, O.O I.1)) :
    K O 1 ⟶ modAb L :=
  biproduct.desc fun I => (sec (O.O I.1) (modAb L)).symm (a I • v I)

@[simp] theorem productLift_component
    (a : ∀ I : Idx ι 1, Γ(X, O.O I.1))
    (v : ∀ I : Idx ι 1, Γ(L, O.O I.1)) (i : ι) :
    toCoch O 1 (productLift O L a v) {i} =
      a ⟨{i}, by simp⟩ • v ⟨{i}, by simp⟩ := by
  rw [toCoch_pos O 1 _ {i} (by simp), productLift,
    biproduct.ι_desc, AddEquiv.apply_symm_apply]

/-- The actual degree-zero free-resolution map of a supported product section. -/
def sectionMap (s : Γ(L, O.O ∅)) : K O 0 ⟶ modAb L :=
  (toCoch_surjective O 0 (at0 (modAb L) O s)
    (at0_conc (modAb L) O s)).choose

theorem sectionMap_cochain (s : Γ(L, O.O ∅)) :
    toCoch O 0 (sectionMap O L s) = at0 (modAb L) O s :=
  (toCoch_surjective O 0 (at0 (modAb L) O s)
    (at0_conc (modAb L) O s)).choose_spec

variable (S : ShortComplex X.Modules)
  (a : ∀ I : Idx ι 1, Γ(X, O.O I.1))
  (v : ∀ I : Idx ι 1, Γ(S.X₂, O.O I.1))
  (s : Γ(S.X₃, O.O ∅))
  (hlift : ∀ i : ι, S.g.app (O.O {i})
    (a ⟨{i}, by simp⟩ • v ⟨{i}, by simp⟩) =
      sres (modAb S.X₃) (O.anti (empty_subset {i})) s)

abbrev abelianRow := S.map (ArithCoh.TwistGeneration.moduleSheafToAb X)

include hlift in
/-- Product lift really lies over the prescribed original supported section. -/
theorem productLift_over :
    productLift O S.X₂ a v ≫ (abelianRow S).g =
      dK O 0 ≫ sectionMap O S.X₃ s := by
  apply toCoch_injective O 1
  rw [toCoch_comp, toCoch_d, sectionMap_cochain]
  funext I
  by_cases hI : I.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hI
    change S.g.app (O.O {i}) (toCoch O 1 (productLift O S.X₂ a v) {i}) =
      (sys (modAb S.X₃) O).d (at0 (modAb S.X₃) O s) {i}
    rw [productLift_component, d_at0_singleton]
    exact hlift i
  · rw [Conc.mapCochain (toCoch_conc O 1 (productLift O S.X₂ a v)) I hI]
    exact ((at0_conc (modAb S.X₃) O s).d I hI).symm

include hlift in
private theorem productLift_boundary_killed :
    (dK O 1 ≫ productLift O S.X₂ a v) ≫ (abelianRow S).g = 0 := by
  rw [Category.assoc, productLift_over O S a v s hlift,
    ← Category.assoc, dK_dK, zero_comp]

variable (hS : (abelianRow S).ShortExact)

/-- The original Cartier-row kernel lift of the product boundary. -/
def productBoundary : K O 2 ⟶ modAb S.X₁ := by
  letI : Mono (abelianRow S).f := hS.mono_f
  exact hS.exact.lift (dK O 1 ≫ productLift O S.X₂ a v)
    (productLift_boundary_killed O S a v s hlift)

theorem productBoundary_inclusion :
    productBoundary O S a v s hlift hS ≫ (abelianRow S).f =
      dK O 1 ≫ productLift O S.X₂ a v := by
  letI : Mono (abelianRow S).f := hS.mono_f
  exact hS.exact.lift_f _ _

theorem productBoundary_closed :
    dK O 2 ≫ productBoundary O S a v s hlift hS = 0 := by
  letI : Mono (abelianRow S).f := hS.mono_f
  apply (cancel_mono (abelianRow S).f).1
  rw [Category.assoc, productBoundary_inclusion,
    ← Category.assoc, dK_dK, zero_comp, zero_comp]

/-- Literal two-summand representative on an original ordered overlap.
The first summand uses the prefix scalar lift and dual-row boundary; the second
is the ideal-row boundary times the suffix dual-line lift. The equation is stated
through the original mono, so it uniquely determines the section of omega. -/
theorem productBoundary_twoSummands {i j : ι} (hij : i < j) :
    S.f.app (O.O {i,j})
      (toCoch O 2 (productBoundary O S a v s hlift hS) {i,j}) =
      (show Γ(X, O.O {i,j}) from X.presheaf.map
          (homOfLE (O.anti (show {i} ⊆ ({i,j} : Finset ι) by simp))).op
          (a ⟨{i}, by simp⟩)) •
        ((show Γ(S.X₂, O.O {i,j}) from sres (modAb S.X₂)
            (O.anti (show {j} ⊆ ({i,j} : Finset ι) by simp)) (v ⟨{j}, by simp⟩)) -
          (show Γ(S.X₂, O.O {i,j}) from sres (modAb S.X₂)
            (O.anti (show {i} ⊆ ({i,j} : Finset ι) by simp)) (v ⟨{i}, by simp⟩))) +
      ((show Γ(X, O.O {i,j}) from X.presheaf.map
          (homOfLE (O.anti (show {j} ⊆ ({i,j} : Finset ι) by simp))).op
          (a ⟨{j}, by simp⟩)) -
        (show Γ(X, O.O {i,j}) from X.presheaf.map
          (homOfLE (O.anti (show {i} ⊆ ({i,j} : Finset ι) by simp))).op
          (a ⟨{i}, by simp⟩))) •
        (show Γ(S.X₂, O.O {i,j}) from sres (modAb S.X₂)
          (O.anti (show {j} ⊆ ({i,j} : Finset ι) by simp)) (v ⟨{j}, by simp⟩)) := by
  have h := congrArg (fun u => toCoch O 2 u {i,j})
    (productBoundary_inclusion O S a v s hlift hS)
  dsimp only at h
  rw [toCoch_comp, toCoch_d] at h
  change S.f.app (O.O {i,j}) _ =
    (sys (modAb S.X₂) O).d (toCoch O 1 (productLift O S.X₂ a v)) {i,j} at h
  rw [System.d_pair _ _ hij, productLift_component, productLift_component] at h
  rw [h]
  let ri : Γ(X, O.O {i}) := a ⟨{i}, by simp⟩
  let rj : Γ(X, O.O {j}) := a ⟨{j}, by simp⟩
  let vi : Γ(S.X₂, O.O {i}) := v ⟨{i}, by simp⟩
  let vj : Γ(S.X₂, O.O {j}) := v ⟨{j}, by simp⟩
  let hi : O.O {i,j} ≤ O.O {i} := O.anti (by simp)
  let hj : O.O {i,j} ≤ O.O {j} := O.anti (by simp)
  have hi_res := Scheme.Modules.map_smul S.X₂ (homOfLE hi) ri vi
  have hj_res := Scheme.Modules.map_smul S.X₂ (homOfLE hj) rj vj
  have hi_map (z : Γ(S.X₂, O.O {i})) :
      sres (modAb S.X₂) hi z = S.X₂.presheaf.map (homOfLE hi).op z := rfl
  have hj_map (z : Γ(S.X₂, O.O {j})) :
      sres (modAb S.X₂) hj z = S.X₂.presheaf.map (homOfLE hj).op z := rfl
  change sres (modAb S.X₂) hj (show Γ(S.X₂, O.O {j}) from rj • vj) -
    sres (modAb S.X₂) hi (show Γ(S.X₂, O.O {i}) from ri • vi) = _
  simp only [hi_map, hj_map]
  rw [hj_res, hi_res, smul_sub, sub_smul]
  abel

end ArithCoh.Faltings.RRSupportedProduct

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RRSupportedProduct.productLift_over,
      ``ArithCoh.Faltings.RRSupportedProduct.productBoundary_inclusion,
      ``ArithCoh.Faltings.RRSupportedProduct.productBoundary_closed,
      ``ArithCoh.Faltings.RRSupportedProduct.productBoundary_twoSummands] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
