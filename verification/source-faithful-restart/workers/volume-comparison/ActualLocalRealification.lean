import ActualPAdicGaloisFrobenioid

/-!
# The actual local realification over the whole Galois orbit base

Source: FrdI Proposition5.3, p103: retain the base category, realify its
divisor monoid, and take the real span of the actual principal-divisor image
as rational functions. For the p-adic divisor coordinate, the actual element
p is fixed at every Galois stage and has ord(p)=1, so that real span is R.

The construction below retains the SAME OrbitObj(Gal(PadicAlgCl p/K)) base
and every base arrow. It maps actual rational functions to their principal
divisors; hence it is intentionally unit-trivial after realification, not a
claim that the original unit/Galois data could have been discarded earlier.

The source operation is stated for the actual fixed-stage rational-function
system B with its divisor map, so the same API applies to the stagewise mu
quotient once that quotient and its descended divisor map are constructed.
We never substitute invariants of an ambient torsion quotient for the
quotient of the fixed prequotient rational functions.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualLocalRealification

open CategoryTheory Iut.Frobenioid

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

abbrev Base := OrbitObj (PAdicGalois.GK p K)

/-- The actual realified local divisor monoid, still on the whole orbit base. -/
abbrev realPhi : DivMonoid.{0} (Base p K) := constPhi (Base p K) ⊤

/-- Principal realified rational functions are included into real divisors. -/
def realDiv : DivHom (realPhi p K).toGrpOn (realPhi p K).toGrpOn where
  app _ := AddMonoidHom.id _
  natural _ _ := rfl

/-- The source local realified model: full Galois orbit base, real divisor
cone, and the actual real span of principal local divisors. -/
abbrev Realified := Model (realPhi p K) (realPhi p K).toGrpOn (realDiv p K)

theorem realified_isFrobenioid :
    IsFrobenioid (Model.toElem (realPhi p K) (realPhi p K).toGrpOn (realDiv p K)) :=
  Model.isFrobenioid

variable {p K}
variable (Γ : AddSubgroup ℝ)
variable (B : GrpOn.{0} (Base p K))
variable (divB : DivHom B (constPhi (Base p K) Γ).toGrpOn)

/-- The canonical inclusion of actual local divisors in their realification. -/
def toRealDivisor : Γ →+ (⊤ : AddSubgroup ℝ) where
  toFun x := ⟨x.val, AddSubgroup.mem_top _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- FrdI Proposition5.3's natural realification functor on the actual local
base. The parameter B is the retained stagewise arithmetic system itself. -/
def realify : Model (constPhi (Base p K) Γ) B divB ⥤ Realified p K where
  obj X := ⟨X.base, toRealDivisor Γ X.α⟩
  map {X Y} f :=
    { deg := f.deg
      base := f.base
      div := toRealDivisor Γ f.div
      div_mem := f.div_mem
      u := toRealDivisor Γ (divB.app X.base f.u)
      rel := by
        exact congrArg (toRealDivisor Γ) f.rel }
  map_id X := by
    apply Model.hom_ext <;> try rfl
    change toRealDivisor Γ (divB.app X.base 0) = 0
    simp only [map_zero]
  map_comp {X Y Z} f g := by
    apply Model.hom_ext <;> try rfl
    change toRealDivisor Γ (divB.app X.base (B.pb f.base g.u + (g.deg : ℕ) • f.u)) =
      toRealDivisor Γ (divB.app Y.base g.u) +
        (g.deg : ℕ) • toRealDivisor Γ (divB.app X.base f.u)
    rw [map_add, map_nsmul, divB.natural]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) rfl (map_nsmul _ _ _))

/-- Realification retains each actual open subgroup/base object literally. -/
@[simp] theorem realify_base (X : Model (constPhi (Base p K) Γ) B divB) :
    ((realify Γ B divB).obj X).base = X.base := rfl

/-- Every original Galois-base arrow remains the same arrow after realification. -/
@[simp] theorem realify_map_base {X Y : Model (constPhi (Base p K) Γ) B divB}
    (f : X ⟶ Y) : ((realify Γ B divB).map f).base = f.base := rfl

/-- The actual Frobenius degree is retained. -/
@[simp] theorem realify_map_deg {X Y : Model (constPhi (Base p K) Γ) B divB}
    (f : X ⟶ Y) : ((realify Γ B divB).map f).deg = f.deg := rfl

/-- Realification changes the rational function by its ACTUAL principal divisor. -/
@[simp] theorem realify_map_rational {X Y : Model (constPhi (Base p K) Γ) B divB}
    (f : X ⟶ Y) : ((realify Γ B divB).map f).u =
      toRealDivisor Γ (divB.app X.base f.u) := rfl

/-- The arithmetic p-adic fixed-stage rational functions, before any mu quotient. -/
abbrev actualRealify (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (Γ : AddSubgroup ℝ) :
    PAdicGalois.GFrob p K Γ ⥤ Realified p K :=
  realify Γ (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ)
    (divGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ)

end Iut.SourceFaithful.ActualLocalRealification
