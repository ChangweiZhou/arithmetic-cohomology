import ActualPAdicGaloisFrobenioid
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Actual local Galois Frobenioids after objectwise roots-of-unity quotient

Sources: IUT II Definition4.9(i),(iii),(iv), and FrdII Example1.1. The
prequotient construction `bGal` has actual fixed PREQUOTIENT rational-function
groups at every actual orbit object G/H. Here EACH such group is quotiented
by its OWN full torsion subgroup. Pullbacks are induced from the original
ones, retaining the whole orbit base, Galois action, divisor and units.

In particular, `(bGal.obj H)/mu(bGal.obj H)` is NOT replaced by the H-invariants
of an ambient quotient. The actual p-adic specialization uses PadicAlgCl p,
its true absolute Galois group and its native ord=-log_p(norm).

Scope: the genuine local x-mu Frobenioid and quotient construction. No q
splitting, primitive/perfect divisor identification beyond the chosen Gamma,
global BPS/localization, synchronized log shift or Corollary3.12 is inferred.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualGaloisMuFrobenioid

open Iut.Frobenioid CategoryTheory

section Objectwise

variable {D : Type} [Category D] (B : GrpOn.{0} D)

/-- Each ACTUAL prequotient rational-function group, modulo its OWN torsion. -/
abbrev MuObj (A : D) := B.obj A ⧸ AddCommGroup.torsion (B.obj A)

def muMap (A : D) : B.obj A →+ MuObj B A := QuotientAddGroup.mk' _

def muPullback {A A' : D} (f : A ⟶ A') : MuObj B A' →+ MuObj B A :=
  QuotientAddGroup.map _ _ (B.pb f) (AddCommGroup.le_comap_torsion _)

@[simp] theorem muPullback_mk {A A' : D} (f : A ⟶ A') (x : B.obj A') :
    muPullback B f (muMap B A' x) = muMap B A (B.pb f x) := rfl

theorem torsion_comap_pullback {A A' : D} (f : A ⟶ A') :
    (AddCommGroup.torsion (B.obj A)).comap (B.pb f) =
      AddCommGroup.torsion (B.obj A') := by
  ext x
  exact (B.pb_injective f).isOfFinAddOrder_iff

theorem muPullback_injective {A A' : D} (f : A ⟶ A') :
    Function.Injective (muPullback B f) := by
  rw [← AddMonoidHom.ker_eq_bot_iff]
  rw [muPullback, QuotientAddGroup.ker_map, torsion_comap_pullback]
  exact QuotientAddGroup.map_mk'_self _

theorem muPullback_bijective_of_fsm {A A' : D} (f : A ⟶ A') (hf : IsFSM f) :
    Function.Bijective (muPullback B f) := by
  refine ⟨muPullback_injective B f, ?_⟩
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨x, hx⟩ := (B.pb_bijective_of_fsm f hf).2 y
    refine ⟨muMap B A' x, ?_⟩
    rw [muPullback_mk, hx]
    rfl

/-- The exact source group-like monoid after objectwise mu quotient. -/
def muGrpOn : GrpOn.{0} D where
  obj := MuObj B
  pb := muPullback B
  pb_id A x := by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      change muMap B A (B.pb (𝟙 A) x) = muMap B A x
      rw [B.pb_id]
  pb_comp f g x := by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      change muMap B _ (B.pb (f ≫ g) x) = muMap B _ (B.pb f (B.pb g x))
      rw [B.pb_comp]
  pb_injective := muPullback_injective B
  pb_bijective_of_fsm := muPullback_bijective_of_fsm B

/-- The original prequotient quotient maps form a natural transformation. -/
def muQuotient : DivHom B (muGrpOn B) where
  app := muMap B
  natural _ _ := rfl

end Objectwise

section Galois

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type} [AddCommGroup M] [DistribMulAction G M]
variable (ell : M →+ ℝ) (hell : ∀ (g : G) (m : M), ell (g • m) = ell m)
variable (Gamma : AddSubgroup ℝ)

/-- The actual fixed-PREQUOTIENT groups from bGal, individually quotiented. -/
abbrev bGalMu : GrpOn.{0} (OrbitObj G) := muGrpOn (bGal G ell hell Gamma)

/-- A valuation into the actual real divisor subgroup kills full torsion. -/
theorem torsion_le_ker_real_div {A : Type} [AddCommGroup A] (f : A →+ Gamma) :
    AddCommGroup.torsion A ≤ f.ker := by
  intro x hx
  have ht := AddCommGroup.le_comap_torsion f hx
  have hbot : AddCommGroup.torsion Gamma = ⊥ :=
    AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp inferInstance
  change f x ∈ AddCommGroup.torsion Gamma at ht
  rw [hbot] at ht
  exact ht

/-- The native divisor descends, without changing its value subgroup. -/
def divGalMu : DivHom (bGalMu G ell hell Gamma) (constPhi (OrbitObj G) Gamma).toGrpOn where
  app A := QuotientAddGroup.lift _ ((divGal G ell hell Gamma).app A)
    (torsion_le_ker_real_div Gamma _)
  natural f x := by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      change (divGal G ell hell Gamma).app _ ((bGal G ell hell Gamma).pb f x) =
        (constPhi (OrbitObj G) Gamma).pb f ((divGal G ell hell Gamma).app _ x)
      exact (divGal G ell hell Gamma).natural f x

@[simp] theorem divGalMu_mk (A : OrbitObj G) (x : (bGal G ell hell Gamma).obj A) :
    (divGalMu G ell hell Gamma).app A (muMap (bGal G ell hell Gamma) A x) =
      (divGal G ell hell Gamma).app A x := rfl

/-- The source unit group is taken in the fixed PREQUOTIENT group first. -/
def prequotientUnits (A : OrbitObj G) : AddSubgroup ((bGal G ell hell Gamma).obj A) :=
  ((divGal G ell hell Gamma).app A).ker

/-- The image of those prequotient units under their own mu quotient. -/
def muUnitImage (A : OrbitObj G) : AddSubgroup ((bGalMu G ell hell Gamma).obj A) :=
  (prequotientUnits G ell hell Gamma A).map (muMap (bGal G ell hell Gamma) A)

/-- This exactly identifies units after the OWN-object quotient, without
replacing them by invariants of an ambient quotient. -/
theorem muUnitImage_eq_ker_div (A : OrbitObj G) :
    muUnitImage G ell hell Gamma A = ((divGalMu G ell hell Gamma).app A).ker := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hx
    induction x using QuotientAddGroup.induction_on with
    | H u => exact ⟨u, hx, rfl⟩

/-- The actual fixed-prequotient rational function embeds in the ambient
G-module before any torsion quotient is taken. -/
def fixedAmbientInclusion (A : OrbitObj G) : (bGal G ell hell Gamma).obj A →+ M where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem fixedAmbientInclusion_injective (A : OrbitObj G) :
    Function.Injective (fixedAmbientInclusion G ell hell Gamma A) :=
  Subtype.val_injective

/-- Its own-object mu quotient embeds in the ambient mu quotient. This is
an IMAGE of prequotient invariants; no equality with postquotient invariants
is asserted. -/
def fixedAmbientMuMap (A : OrbitObj G) :
    (bGalMu G ell hell Gamma).obj A →+ (M ⧸ AddCommGroup.torsion M) :=
  QuotientAddGroup.map _ _ (fixedAmbientInclusion G ell hell Gamma A)
    (AddCommGroup.le_comap_torsion _)

theorem fixedAmbientMuMap_injective (A : OrbitObj G) :
    Function.Injective (fixedAmbientMuMap G ell hell Gamma A) := by
  have ht : (AddCommGroup.torsion M).comap (fixedAmbientInclusion G ell hell Gamma A) =
      AddCommGroup.torsion ((bGal G ell hell Gamma).obj A) := by
    ext x
    exact (fixedAmbientInclusion_injective G ell hell Gamma A).isOfFinAddOrder_iff
  change Function.Injective (QuotientAddGroup.map
    (AddCommGroup.torsion ((bGal G ell hell Gamma).obj A))
    (AddCommGroup.torsion M) (fixedAmbientInclusion G ell hell Gamma A)
    (AddCommGroup.le_comap_torsion _))
  rw [← AddMonoidHom.ker_eq_bot_iff]
  rw [QuotientAddGroup.ker_map, ht]
  exact QuotientAddGroup.map_mk'_self _

/-- The actual source model construction gives the local x-mu Frobenioid. -/
abbrev GaloisMuModel : Type :=
  Model (constPhi (OrbitObj G) Gamma) (bGalMu G ell hell Gamma) (divGalMu G ell hell Gamma)

theorem galoisMuModel_isFrobenioid :
    IsFrobenioid (Model.toElem (constPhi (OrbitObj G) Gamma)
      (bGalMu G ell hell Gamma) (divGalMu G ell hell Gamma)) :=
  Model.isFrobenioid

/-- Quotient the actual rational functions, retaining the same orbit base,
divisor object, degree and zero divisor. -/
def quotientFunctor : GaloisModel G ell hell Gamma ⥤ GaloisMuModel G ell hell Gamma where
  obj X := ⟨X.base, X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := muMap (bGal G ell hell Gamma) _ f.u
      rel := f.rel }
  map_id X := by
    apply Model.hom_ext <;> rfl
  map_comp f g := by
    apply Model.hom_ext <;> rfl

@[simp] theorem quotientFunctor_obj_base (X : GaloisModel G ell hell Gamma) :
    ((quotientFunctor G ell hell Gamma).obj X).base = X.base := rfl

@[simp] theorem quotientFunctor_obj_divisor (X : GaloisModel G ell hell Gamma) :
    ((quotientFunctor G ell hell Gamma).obj X).α = X.α := rfl

end Galois

section PAdic

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Actual p-adic prequotient invariant rational functions, modulo their own
full roots of unity, on the actual entire OrbitObj(G_K) base. -/
abbrev actualBMu (Gamma : AddSubgroup ℝ) :=
  bGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Gamma

abbrev ActualFrobMu (Gamma : AddSubgroup ℝ) :=
  GaloisMuModel (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Gamma

theorem actualFrobMu_isFrobenioid (Gamma : AddSubgroup ℝ) :
    IsFrobenioid (Model.toElem (constPhi (OrbitObj (PAdicGalois.GK p K)) Gamma)
      (actualBMu p K Gamma)
      (divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Gamma)) :=
  galoisMuModel_isFrobenioid _ _ _ _

def actualQuotientFunctor (Gamma : AddSubgroup ℝ) :
    PAdicGalois.GFrob p K Gamma ⥤ ActualFrobMu p K Gamma :=
  quotientFunctor _ _ _ _

end PAdic

end Iut.SourceFaithful.ActualGaloisMuFrobenioid
