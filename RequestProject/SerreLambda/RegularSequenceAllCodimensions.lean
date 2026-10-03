module

public import RequestProject.SerreLambda.RegularSequenceTopExt
public import RequestProject.SerreLambda.RegularSequenceExtVanishing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Actual regular-equation Ext in every codimension

The empty-equation branch uses actual Ext^0 = Hom and the actual quotient by
the zero ideal. It is not an extra hypothesis. Positive codimension uses the
constructed finite resolution and its normalized Yoneda generator. These
remain module Ext calculations; geometric gluing and trace are separate.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

universe u

variable {B : Type u} [CommRing B]

theorem zeroEquationIdeal_eq_bot (f : Fin 0 → B) :
    Ideal.span (Set.range f) = ⊥ := by
  have h : Set.range f = ∅ := by ext x; simp
  rw [h, Ideal.span_empty]

/-- The existing empty-ideal quotient equivalence, transported only along
the proved equality of the actual empty-family ideal with zero. -/
def zeroEquationQuotientEquiv (f : Fin 0 → B) :
    (B ⧸ Ideal.span (Set.range f)) ≃ₗ[B] B :=
  (Submodule.quotEquivOfEq _ _ (zeroEquationIdeal_eq_bot f)).trans
    (AlgEquiv.quotientBot B B).toLinearEquiv

@[simp] theorem zeroEquationQuotientEquiv_mk (f : Fin 0 → B) (b : B) :
    zeroEquationQuotientEquiv f (Ideal.Quotient.mk (Ideal.span (Set.range f)) b) = b := rfl

@[simp] theorem zeroEquationQuotientEquiv_one (f : Fin 0 → B) :
    zeroEquationQuotientEquiv f 1 = 1 := by
  simpa only [map_one] using zeroEquationQuotientEquiv_mk f 1

@[simp] theorem zeroEquationQuotientEquiv_symm_one (f : Fin 0 → B) :
    (zeroEquationQuotientEquiv f).symm 1 = 1 := by
  apply (zeroEquationQuotientEquiv f).injective
  rw [LinearEquiv.apply_symm_apply, zeroEquationQuotientEquiv_one]

/-- Actual Ext^0 is Hom from the actual quotient. Precomposing with its
actual quotient-by-zero inverse and evaluating at one gives the scalar. -/
def equationZeroExtScalarEquiv (f : Fin 0 → B) :
    Ext (equationSyzygy f 0) (ModuleCat.of B B) 0 ≃ₗ[B] B :=
  (Ext.linearEquiv₀ (R := B) (X := equationSyzygy f 0) (Y := ModuleCat.of B B)).trans
    ((ModuleCat.homLinearEquiv (R := B) (S := B)
      (M := equationSyzygy f 0) (N := ModuleCat.of B B)).trans
      ((zeroEquationQuotientEquiv f).symm.dualMap.trans
        (LinearMap.ringLmapEquivSelf B B B)))

theorem equationZeroExtScalarEquiv_mk (f : Fin 0 → B)
    (φ : equationSyzygy f 0 ⟶ ModuleCat.of B B) :
    equationZeroExtScalarEquiv f (Ext.mk₀ φ) =
      φ.hom ((zeroEquationQuotientEquiv f).symm 1) := by
  have h : Ext.linearEquiv₀ (R := B) (Ext.mk₀ φ) = φ :=
    (Ext.mk₀_bijective _ _).injective
      (Ext.mk₀_linearEquiv₀_apply (R := B) (Ext.mk₀ φ))
  change ((Ext.linearEquiv₀ (R := B) (Ext.mk₀ φ)).hom)
    ((zeroEquationQuotientEquiv f).symm 1) = _
  rw [h]

/-- The codimension-zero comparison has the same actual quotient target as
the positive-codimension comparison. -/
def equationZeroExtQuotientEquiv (f : Fin 0 → B) :
    Ext (equationSyzygy f 0) (ModuleCat.of B B) 0 ≃ₗ[B]
      B ⧸ Ideal.span (Set.range f) :=
  (equationZeroExtScalarEquiv f).trans (zeroEquationQuotientEquiv f).symm

/-- The empty-equation generator is the actual Ext^0 class of the canonical
quotient-by-zero map to the ambient ring. -/
def equationZeroExtGenerator (f : Fin 0 → B) :
    Ext (equationSyzygy f 0) (ModuleCat.of B B) 0 :=
  Ext.mk₀ (ModuleCat.ofHom (zeroEquationQuotientEquiv f).toLinearMap)

@[simp] theorem equationZeroExtGenerator_normalization (f : Fin 0 → B) :
    equationZeroExtQuotientEquiv f (equationZeroExtGenerator f) = 1 := by
  change (zeroEquationQuotientEquiv f).symm
    (equationZeroExtScalarEquiv f
      (Ext.mk₀ (ModuleCat.ofHom (zeroEquationQuotientEquiv f).toLinearMap))) = 1
  rw [equationZeroExtScalarEquiv_mk]
  change (zeroEquationQuotientEquiv f).symm
    (zeroEquationQuotientEquiv f ((zeroEquationQuotientEquiv f).symm 1)) = 1
  rw [LinearEquiv.apply_symm_apply, zeroEquationQuotientEquiv_symm_one]

/-- Actual top Ext equals the actual equation quotient in every codimension,
with the empty-family branch supplied by the explicit Ext^0/Hom construction. -/
def equationExtTopQuotientEquiv : ∀ {n} (f : Fin n → B),
    RegularEquationFamily n f →
      Ext (equationSyzygy f 0) (ModuleCat.of B B) n ≃ₗ[B]
        B ⧸ Ideal.span (Set.range f)
  | 0, f, _ => equationZeroExtQuotientEquiv f
  | n + 1, f, hf => equationTopExtQuotientEquiv f hf

def equationExtTopGenerator : ∀ {n} (f : Fin n → B),
    RegularEquationFamily n f → Ext (equationSyzygy f 0) (ModuleCat.of B B) n
  | 0, f, _ => equationZeroExtGenerator f
  | n + 1, f, hf => equationTopExtGenerator f hf

@[simp] theorem equationExtTopGenerator_normalization {n : ℕ} (f : Fin n → B)
    (hf : RegularEquationFamily n f) :
    equationExtTopQuotientEquiv f hf (equationExtTopGenerator f hf) = 1 := by
  cases n with
  | zero => exact equationZeroExtGenerator_normalization f
  | succ n => exact equationTopExtGenerator_normalization f hf

/-- Public actual-list interface, including the empty list, with Mathlib's
actual weak regularity and actual equation ideal. -/
def weaklyRegular_topExtQuotientEquiv (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs) :
    Ext (ModuleCat.of B (B ⧸ Ideal.ofList rs)) (ModuleCat.of B B) rs.length ≃ₗ[B]
      B ⧸ Ideal.ofList rs := by
  have hI : Ideal.span (Set.range rs.get) = Ideal.ofList rs := by
    rw [← ofList_ofFn_ideal, List.ofFn_get]
  rw [← hI]
  exact equationExtTopQuotientEquiv rs.get
    (regularEquationFamily_of_isWeaklyRegular rs.get (by simpa using h))

theorem weaklyRegular_ext_eq_zero_of_ne_length (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs) (q : ℕ) (hq : q ≠ rs.length)
    (e : Ext (ModuleCat.of B (B ⧸ Ideal.ofList rs)) (ModuleCat.of B B) q) : e = 0 := by
  have hI : Ideal.span (Set.range rs.get) = Ideal.ofList rs := by
    rw [← ofList_ofFn_ideal, List.ofFn_get]
  have hv := equationExt_eq_zero_of_ne_top rs.get
    (regularEquationFamily_of_isWeaklyRegular rs.get (by simpa using h)) q hq
  change ∀ e' : Ext (ModuleCat.of B (B ⧸ Ideal.span (Set.range rs.get)))
    (ModuleCat.of B B) q, e' = 0 at hv
  rw [hI] at hv
  exact hv e

end ArithCoh.SerreLambda
