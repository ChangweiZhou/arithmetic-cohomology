import RequestProject.Parshin.PicardTheoremBFromStableModel.Orders
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual one-condition normalization kernel in component coordinates.
Geometric normalization and Riemann--Roch must supply these coordinates. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
open PowerSeries
variable {k : Type*} [Field k]

def poleDifference : ((Fin 5 → k) × (Fin 2 → k)) →ₗ[k] k where
  toFun p := p.1 0-p.2 0
  map_add' := by intros; simp;ring
  map_smul' := by intros; simp [smul_eq_mul];ring

abbrev MatchedQuadratics (k : Type*) [Field k] := LinearMap.ker (poleDifference (k:=k))

/-- Ordered coordinates B0,B1,B2,B3,B4,B5 on the actual compatibility kernel.
The shared main/tail pole coefficient is B5; B0 is tail-regular. -/
def gluingFrame : MatchedQuadratics k ≃ₗ[k] (Fin 6 → k) where
  toFun p := ![p.val.2 1,p.val.1 4,p.val.1 3,p.val.1 2,p.val.1 1,p.val.1 0]
  invFun q := ⟨(![q 5,q 4,q 3,q 2,q 1],![q 5,q 0]),by simp [poleDifference]⟩
  left_inv p := by
    have hp : p.val.1 0=p.val.2 0 := sub_eq_zero.mp p.property
    apply Subtype.ext
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> simp [hp]
  right_inv q := by
    funext i
    fin_cases i <;> rfl
  map_add' := by intros; ext i;fin_cases i <;> rfl
  map_smul' := by intros; ext i;fin_cases i <;> rfl

def gluedBasis : Module.Basis (Fin 6) k (MatchedQuadratics k) :=
  (Pi.basisFun k (Fin 6)).map (gluingFrame (k:=k)).symm

/-- Dimension six comes from the compatibility kernel, not a separately
postulated six-coordinate Petri target. -/
theorem matched_finrank : Module.finrank k (MatchedQuadratics k)=6 := by
  rw [Module.finrank_eq_card_basis (gluedBasis (k:=k))]
  simp

lemma matching_surjective : Function.Surjective (poleDifference (k:=k)) := by
  intro c
  exact ⟨(![c,0,0,0,0],0),by simp [poleDifference]⟩

/-- Independence from actual local restrictions; no basis of the main
component is assumed. Its dimension is a Riemann--Roch input. -/
def mainComponentBasis {V : Type*} [AddCommGroup V] [Module k V]
    (v : Fin 5 → V) (restriction : V →ₗ[k] k⟦X⟧) (u : Fin 5 → k⟦X⟧)
    (hu : ∀ i,PowerSeries.coeff 0 (u i)≠0)
    (hr : ∀ i,restriction (v i)=orderedSeries u i) (hdim : Module.finrank k V=5) :
    Module.Basis (Fin 5) k V :=
  basisOfLinearIndependentOfCardEqFinrank
    (LinearIndependent.of_comp restriction (by
      have he : restriction ∘ v=orderedSeries u := funext hr
      rw [he]
      exact five_main_orders_independent u hu))
    (by simpa using hdim.symm)

end ArithCoh.Parshin.PicardTheoremBFromStableModel
