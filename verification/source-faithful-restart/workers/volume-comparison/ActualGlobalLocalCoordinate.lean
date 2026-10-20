import ActualLocalRealification
import ActualGlobalRealified

/-!
# Arithmetic global-to-local realified coordinate functors

The source localization of IUT I Example3.5(i), p84, includes a prescribed
local-degree normalization. This file constructs the genuine functor from
the actual global realified number-field Frobenioid to the actual local
realified Frobenioid, over the top object of the FULL local Galois orbit
base, for an explicit positive coordinate factor.

It does not identify a raw coordinate projection or an arbitrary positive
factor with the native rho_v. That specialization additionally requires the
actual local-field embedding, the conversion from discrete ord_w to the
Q_p spectral norm, ramification, and the source's local-degree factor.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualGlobalLocalCoordinate

open CategoryTheory NumberField Iut.Frobenioid
open Iut.SourceFaithful.ActualLocalRealification

universe u

variable (F : Type u) [Field F] [NumberField F]
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable (w : FinitePlace F) (c : ℝ) (hc : 0 < c)

/-- The actual finite-place arithmetic-divisor coordinate, with its
normalization factor explicitly visible. -/
def coordinate : ArithDiv F →+ (⊤ : AddSubgroup ℝ) where
  toFun x := ⟨c * x.1 w, AddSubgroup.mem_top _⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp [mul_add]

/-- Actual arithmetic global object and morphism data map to the local
realification, retaining Frobenius degrees and landing at the top orbit. -/
def coordinateFunctor : GlobalRealified F ⥤ Realified p K where
  obj X := ⟨OrbitObj.top, coordinate F w c X.α⟩
  map {X Y} f :=
    { deg := f.deg
      base := 𝟙 _
      div := coordinate F w c f.div
      div_mem := mul_nonneg hc.le (f.div_mem.1 w)
      u := coordinate F w c f.u.val
      rel := by
        change (f.deg : ℕ) • coordinate F w c X.α + coordinate F w c f.div =
          coordinate F w c Y.α + coordinate F w c f.u.val
        have h := congrArg (coordinate F w c) f.rel
        change coordinate F w c ((f.deg : ℕ) • X.α + f.div) =
          coordinate F w c (Y.α + f.u.val) at h
        simpa only [map_add, map_nsmul] using h }
  map_id X := by
    apply Model.hom_ext <;> try rfl
    · exact map_zero _
    · exact map_zero _
  map_comp {X Y Z} f g := by
    apply Model.hom_ext <;> try rfl
    · change coordinate F w c (g.div + (g.deg : ℕ) • f.div) =
        coordinate F w c g.div + (g.deg : ℕ) • coordinate F w c f.div
      rw [map_add, map_nsmul]
    · change coordinate F w c ((g.u + (g.deg : ℕ) • f.u).val) =
        coordinate F w c g.u.val + (g.deg : ℕ) • coordinate F w c f.u.val
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) rfl (map_nsmul _ _ _))

@[simp] theorem coordinateFunctor_base (X : GlobalRealified F) :
    ((coordinateFunctor F p K w c hc).obj X).base = OrbitObj.top := rfl

@[simp] theorem coordinateFunctor_divisor (X : GlobalRealified F) :
    (((coordinateFunctor F p K w c hc).obj X).α : ℝ) = c * X.α.1 w := rfl

@[simp] theorem coordinateFunctor_degree {X Y : GlobalRealified F} (f : X ⟶ Y) :
    ((coordinateFunctor F p K w c hc).map f).deg = f.deg := rfl

/-- The local rational coordinate is computed from the actual global
principal divisor, not chosen independently. -/
@[simp] theorem coordinateFunctor_rational {X Y : GlobalRealified F} (f : X ⟶ Y) :
    (((coordinateFunctor F p K w c hc).map f).u : ℝ) = c * f.u.val.1 w := rfl

end Iut.SourceFaithful.ActualGlobalLocalCoordinate
