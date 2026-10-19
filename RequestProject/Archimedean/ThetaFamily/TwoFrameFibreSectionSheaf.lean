import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Two-frame receiver on actual fibre-valued sections

Both section sheaves below are independently defined on their original fibre
families. A common scalar local predicate specifies coefficient regularity.
Matching actual transitions construct the comparison; no comparison map or
realization isomorphism is an input. The analytic application must instantiate
the scalar predicate and prove its preservation under the parameter slice.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace Opposite

namespace ArithCoh.Archimedean.ThetaFamily.TwoFrameFibreSectionSheaf

variable {B : TopCat.{0}}

/-- Only the actual whole-open coordinates and their shared transition are
inputs. The two actual fibre families need not be definitionally equal. -/
structure Data (F G : B → ModuleCat.{0} ℂ) where
  opens : Bool → Opens B
  covers : ∀ x : B, x ∈ opens false ∨ x ∈ opens true
  familyCoord : ∀ i (x : opens i), F x.val ≃ₗ[ℂ] ℂ
  originalCoord : ∀ i (x : opens i), G x.val ≃ₗ[ℂ] ℂ
  transition : (opens false ⊓ opens true : Opens B) → ℂ
  family_change : ∀ (x : (opens false ⊓ opens true : Opens B)) (v : F x.val),
    familyCoord false ⟨x.val, x.property.1⟩ v =
      transition x * familyCoord true ⟨x.val, x.property.2⟩ v
  original_change : ∀ (x : (opens false ⊓ opens true : Opens B)) (v : G x.val),
    originalCoord false ⟨x.val, x.property.1⟩ v =
      transition x * originalCoord true ⟨x.val, x.property.2⟩ v

variable {F G : B → ModuleCat.{0} ℂ}

/-- Nonvanishing follows from the two genuine coordinate equivalences. -/
theorem transition_ne_zero (d : Data F G)
    (x : (d.opens false ⊓ d.opens true : Opens B)) : d.transition x ≠ 0 := by
  intro hzero
  let v := (d.familyCoord true ⟨x.val, x.property.2⟩).symm 1
  have h := d.family_change x v
  rw [hzero, zero_mul] at h
  have hv : v = 0 := (d.familyCoord false ⟨x.val, x.property.1⟩).injective
    (h.trans (map_zero _).symm)
  have hunit := congrArg (d.familyCoord true ⟨x.val, x.property.2⟩) hv
  have hone : (1 : ℂ) = 0 := by
    simpa only [v, LinearEquiv.apply_symm_apply, map_zero] using hunit
  exact one_ne_zero hone

def frameMap (d : Data F G) (i : Bool) (x : d.opens i) : F x.val ≃ₗ[ℂ] G x.val :=
  (d.familyCoord i x).trans (d.originalCoord i x).symm

/-- Identical transitions identify the independently constructed local maps. -/
theorem frameMap_overlap (d : Data F G) (x : B)
    (h₀ : x ∈ d.opens false) (h₁ : x ∈ d.opens true) :
    frameMap d false ⟨x, h₀⟩ = frameMap d true ⟨x, h₁⟩ := by
  apply LinearEquiv.ext
  intro v
  apply (d.originalCoord false ⟨x, h₀⟩).injective
  change d.originalCoord false ⟨x, h₀⟩
      ((d.originalCoord false ⟨x, h₀⟩).symm (d.familyCoord false ⟨x, h₀⟩ v)) =
    d.originalCoord false ⟨x, h₀⟩
      ((d.originalCoord true ⟨x, h₁⟩).symm (d.familyCoord true ⟨x, h₁⟩ v))
  rw [LinearEquiv.apply_symm_apply, d.original_change ⟨x, h₀, h₁⟩,
    LinearEquiv.apply_symm_apply, d.family_change ⟨x, h₀, h₁⟩]

/-- The global map is derived from the two local maps, retaining actual fibres. -/
def fibreEquiv (d : Data F G) (x : B) : F x ≃ₗ[ℂ] G x := by
  classical
  exact if h : x ∈ d.opens false then frameMap d false ⟨x, h⟩
    else frameMap d true ⟨x, (d.covers x).resolve_left h⟩

theorem fibreEquiv_eq_frameMap (d : Data F G) (i : Bool) (x : d.opens i) :
    fibreEquiv d x.val = frameMap d i x := by
  classical
  cases i with
  | false => simp only [fibreEquiv, dif_pos x.property]
  | true =>
      by_cases h : x.val ∈ d.opens false
      · rw [fibreEquiv, dif_pos h]
        exact frameMap_overlap d x.val h x.property
      · simp only [fibreEquiv, dif_neg h]

/-- The actual original coefficient is exactly the actual family coefficient. -/
theorem originalCoord_fibreEquiv (d : Data F G) (i : Bool)
    (x : d.opens i) (v : F x.val) :
    d.originalCoord i x (fibreEquiv d x.val v) = d.familyCoord i x v := by
  rw [fibreEquiv_eq_frameMap d i x]
  exact (d.originalCoord i x).apply_symm_apply _

theorem familyCoord_fibreEquiv_symm (d : Data F G) (i : Bool)
    (x : d.opens i) (v : G x.val) :
    d.familyCoord i x ((fibreEquiv d x.val).symm v) = d.originalCoord i x v := by
  have h := originalCoord_fibreEquiv d i x ((fibreEquiv d x.val).symm v)
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

/-- The regularity condition is imposed independently on both original frame
coefficients. It does not transport a predicate along the comparison map. -/
def coefficientPredicate (T : B → ModuleCat.{0} ℂ) (U : Bool → Opens B)
    (c : ∀ i (x : U i), T x.val ≃ₗ[ℂ] ℂ)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ)) :
    TopCat.LocalPredicate (fun x : B => T x) where
  pred {V} s := ∀ i, P.pred (fun x : (V ⊓ U i : Opens B) =>
    c i ⟨x.val, x.property.2⟩ (s ⟨x.val, x.property.1⟩))
  res {V W} j s hs i := by
    exact P.res (homOfLE (inf_le_inf j.le le_rfl)) _ (hs i)
  locality {V} s hs i := by
    apply P.locality
    intro x
    obtain ⟨W, hx, j, hW⟩ := hs ⟨x.val, x.property.1⟩
    refine ⟨W ⊓ U i, ⟨hx, x.property.2⟩,
      homOfLE (inf_le_inf j.le le_rfl), ?_⟩
    exact hW i

abbrev Sections (T : B → ModuleCat.{0} ℂ) (U : Bool → Opens B)
    (c : ∀ i (x : U i), T x.val ≃ₗ[ℂ] ℂ)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ)) (V : Opens B) :=
  {s : ∀ x : V, T x.val // (coefficientPredicate T U c P).pred s}

/-- A genuine sheaf of dependent sections in the given actual fibres. -/
def sectionSheaf (T : B → ModuleCat.{0} ℂ) (U : Bool → Opens B)
    (c : ∀ i (x : U i), T x.val ≃ₗ[ℂ] ℂ)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ)) : TopCat.Sheaf (Type 0) B :=
  TopCat.subsheafToTypes (coefficientPredicate T U c P)

def sectionEquiv (d : Data F G) (P : TopCat.LocalPredicate (fun _ : B => ℂ))
    (V : Opens B) :
    Sections F d.opens d.familyCoord P V ≃ Sections G d.opens d.originalCoord P V where
  toFun s := ⟨fun x => fibreEquiv d x.val (s.val x), by
    intro i
    convert s.property i using 1
    funext x
    exact originalCoord_fibreEquiv d i ⟨x.val, x.property.2⟩ _⟩
  invFun s := ⟨fun x => (fibreEquiv d x.val).symm (s.val x), by
    intro i
    convert s.property i using 1
    funext x
    exact familyCoord_fibreEquiv_symm d i ⟨x.val, x.property.2⟩ _⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    exact (fibreEquiv d x.val).symm_apply_apply _
  right_inv s := by
    apply Subtype.ext
    funext x
    exact (fibreEquiv d x.val).apply_symm_apply _

/-- The section comparison commutes with restriction literally pointwise. -/
theorem sectionEquiv_restrict (d : Data F G)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ))
    {V W : Opens B} (h : W ≤ V) (s : Sections F d.opens d.familyCoord P V) :
    (fun x : W => (sectionEquiv d P V s).val ⟨x.val, h x.property⟩) =
      (fun x : W => fibreEquiv d x.val (s.val ⟨x.val, h x.property⟩)) := rfl

/-- The isomorphism is constructed; it is not a supplied realization premise. -/
def sectionSheafIso (d : Data F G) (P : TopCat.LocalPredicate (fun _ : B => ℂ)) :
    sectionSheaf F d.opens d.familyCoord P ≅
      sectionSheaf G d.opens d.originalCoord P where
  hom := ⟨{ app := fun V => CategoryTheory.asHom (fun s => sectionEquiv d P V.unop s),
             naturality := by
               intro V W j
               funext s
               apply Subtype.ext
               funext x
               rfl }⟩
  inv := ⟨{ app := fun V => CategoryTheory.asHom (fun s => (sectionEquiv d P V.unop).symm s),
             naturality := by
               intro V W j
               funext s
               apply Subtype.ext
               funext x
               rfl }⟩
  hom_inv_id := by
    apply CategoryTheory.Sheaf.Hom.ext
    apply NatTrans.ext
    funext V
    funext s
    exact (sectionEquiv d P V.unop).symm_apply_apply s
  inv_hom_id := by
    apply CategoryTheory.Sheaf.Hom.ext
    apply NatTrans.ext
    funext V
    funext s
    exact (sectionEquiv d P V.unop).apply_symm_apply s

/-- The evaluation square at the original fibre is explicit. -/
theorem sectionEquiv_evaluate (d : Data F G)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ)) (V : Opens B)
    (s : Sections F d.opens d.familyCoord P V) (x : V) :
    (sectionEquiv d P V s).val x = fibreEquiv d x.val (s.val x) := rfl

/-- The scalar regularity facts needed to retain the linear section structure.
For holomorphic coefficients these are the usual zero, sum and scalar rules. -/
structure ScalarLinear (P : TopCat.LocalPredicate (fun _ : B => ℂ)) : Prop where
  zero : ∀ V : Opens B, P.pred (fun _ : V => (0 : ℂ))
  add : ∀ (V : Opens B) (a b : V → ℂ), P.pred a → P.pred b →
    P.pred (fun x => a x + b x)
  smul : ∀ (V : Opens B) (r : ℂ) (a : V → ℂ), P.pred a →
    P.pred (fun x => r • a x)

def sectionSubmodule (T : B → ModuleCat.{0} ℂ) (U : Bool → Opens B)
    (c : ∀ i (x : U i), T x.val ≃ₗ[ℂ] ℂ)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ)) (hP : ScalarLinear P)
    (V : Opens B) : Submodule ℂ (∀ x : V, T x.val) where
  carrier := {s | (coefficientPredicate T U c P).pred s}
  zero_mem' := by
    intro i
    simpa only [Pi.zero_apply, map_zero] using hP.zero (V ⊓ U i)
  add_mem' := by
    intro s t hs ht i
    simpa only [Pi.add_apply, map_add] using hP.add (V ⊓ U i) _ _ (hs i) (ht i)
  smul_mem' := by
    intro r s hs i
    simpa only [Pi.smul_apply, map_smul] using hP.smul (V ⊓ U i) r _ (hs i)

/-- The same section map is complex linear on every actual open. -/
def sectionLinearEquiv (d : Data F G)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ)) (hP : ScalarLinear P)
    (V : Opens B) :
    sectionSubmodule F d.opens d.familyCoord P hP V ≃ₗ[ℂ]
      sectionSubmodule G d.opens d.originalCoord P hP V where
  toEquiv := sectionEquiv d P V
  map_add' s t := by
    apply Subtype.ext
    funext x
    exact (fibreEquiv d x.val).map_add _ _
  map_smul' r s := by
    apply Subtype.ext
    funext x
    exact (fibreEquiv d x.val).map_smul _ _

/-- Pointwise scalar-function compatibility is already present, independently
of the later holomorphic scalar-ring packaging. -/
theorem fibreEquiv_scalarFunction (d : Data F G) (V : Opens B)
    (a : V → ℂ) (s : ∀ x : V, F x.val) (x : V) :
    fibreEquiv d x.val (a x • s x) = a x • fibreEquiv d x.val (s x) :=
  (fibreEquiv d x.val).map_smul _ _

section ParameterRestriction

variable {Y : TopCat.{0}} (j : Y → B) (hj : Continuous j)

def preimageOpen (V : Opens B) : Opens Y := ⟨j ⁻¹' V, V.isOpen.preimage hj⟩

def Data.pullback (d : Data F G) : Data (fun y : Y => F (j y)) (fun y : Y => G (j y)) where
  opens i := preimageOpen j hj (d.opens i)
  covers y := d.covers (j y)
  familyCoord i y := d.familyCoord i ⟨j y.val, y.property⟩
  originalCoord i y := d.originalCoord i ⟨j y.val, y.property⟩
  transition y := d.transition ⟨j y.val, y.property⟩
  family_change y v := d.family_change ⟨j y.val, y.property⟩ v
  original_change y v := d.original_change ⟨j y.val, y.property⟩ v

theorem fibreEquiv_pullback (d : Data F G) (y : Y) :
    fibreEquiv (Data.pullback j hj d) y = fibreEquiv d (j y) := by
  classical
  rfl

/-- This scalar-only premise is where the analytic composition theorem for
the actual parameter slice is used. It contains no fibre realization. -/
def ScalarPullbackPreserves
    (P : TopCat.LocalPredicate (fun _ : B => ℂ))
    (Q : TopCat.LocalPredicate (fun _ : Y => ℂ)) : Prop :=
  ∀ (V : Opens B) (a : V → ℂ), P.pred a →
    Q.pred (fun y : preimageOpen j hj V => a ⟨j y.val, y.property⟩)

def restrictParameter (T : B → ModuleCat.{0} ℂ) (U : Bool → Opens B)
    (c : ∀ i (x : U i), T x.val ≃ₗ[ℂ] ℂ)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ))
    (Q : TopCat.LocalPredicate (fun _ : Y => ℂ))
    (hPQ : ScalarPullbackPreserves j hj P Q) (V : Opens B)
    (s : Sections T U c P V) :
    Sections (fun y : Y => T (j y))
      (fun i => preimageOpen j hj (U i))
      (fun i y => c i ⟨j y.val, y.property⟩) Q (preimageOpen j hj V) :=
  ⟨fun y => s.val ⟨j y.val, y.property⟩, by
    intro i
    exact hPQ (V ⊓ U i) _ (s.property i)⟩

/-- Parameter restriction commutes with the constructed realization on the
actual restricted section carriers. Take `j x = (x, q)` for a parameter slice. -/
theorem sectionEquiv_parameter_square (d : Data F G)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ))
    (Q : TopCat.LocalPredicate (fun _ : Y => ℂ))
    (hPQ : ScalarPullbackPreserves j hj P Q) (V : Opens B)
    (s : Sections F d.opens d.familyCoord P V) :
    restrictParameter j hj G d.opens d.originalCoord P Q hPQ V
        (sectionEquiv d P V s) =
      sectionEquiv (Data.pullback j hj d) Q (preimageOpen j hj V)
        (restrictParameter j hj F d.opens d.familyCoord P Q hPQ V s) := by
  apply Subtype.ext
  funext y
  rfl

theorem sectionEquiv_parameter_evaluate (d : Data F G)
    (P : TopCat.LocalPredicate (fun _ : B => ℂ))
    (Q : TopCat.LocalPredicate (fun _ : Y => ℂ))
    (hPQ : ScalarPullbackPreserves j hj P Q) (V : Opens B)
    (s : Sections F d.opens d.familyCoord P V) (y : preimageOpen j hj V) :
    (restrictParameter j hj G d.opens d.originalCoord P Q hPQ V
      (sectionEquiv d P V s)).val y =
        fibreEquiv d (j y.val) (s.val ⟨j y.val, y.property⟩) := rfl

end ParameterRestriction

end ArithCoh.Archimedean.ThetaFamily.TwoFrameFibreSectionSheaf
