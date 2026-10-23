import GateADoubleOriginal

/-!
# Fixed fibre points and membership in the doubled subgroup (Gate A, premise `H`)

The doubled subgroup `Π_Ÿ` of `GateADoubleCover` is the kernel of the deck character of the
`ℤ × ℤ/2`-torsor `Ÿ`. This module proves the two facts that turn a rational point of `Ÿ` into
the containment of a point section in `Π_Ÿ`:

* `deckCharacter_eq_one_of_fixes` (generic): for a deck torsor, an automorphism of the fibre
  functor that fixes ANY point of the fibre lies in the kernel of the deck character (the deck
  action commutes with the automorphism and is free). So the stabilizer of every fibre point is
  the same normal subgroup, and no choice of base point is involved;
* `mem_piYddot_of_fixes`: the same for `Π_Ÿ = ker character₂`;
* `fibrePt`, `galoisFibre_fibrePt`, `lift_fixed`: the fibre point of `Ÿ` defined by a geometric
  point `t` of the two-chart cover (on sheet `0`), and its invariance under every element of the
  decomposition group that fixes the chart roots `a`, `b` of `t`;
* presentation layer (`presYddot`, `presF`, `presG`, `presYY`, `mem_presPiYddot_of_fixes`,
  `exists_fixed_presFibre`): the same statements on any presentation EQUAL to the original Galois
  presentation, in the form used by `GateADoubleOriginal.doubledSubgroup`, for an ARBITRARY
  geometric-point field `Ω'` (in particular the closure used at rational points).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold

namespace Iut.SourceFaithful.GateAPointFixed

/-! ### Deck torsors: the stabilizer of every fibre point is the kernel of the deck character -/

section Deck
variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w} {D : Type*} [CommGroup D]

theorem deckCharacter_eq_one_of_fixes (c : C) (δ : D →* Aut c) (x₀ : F.obj c)
    (h : FibreAut.IsDeckTorsor (F := F) c δ) (α : FibreAut F) (x : F.obj c)
    (hx : α.app c x = x) : FibreAut.deckCharacter c δ x₀ h α = 1 := by
  obtain ⟨d, hd, -⟩ := h x₀ x
  have key : FibreAut.deckAct c δ (d * FibreAut.deckCharacter c δ x₀ h α) x₀ =
      FibreAut.deckAct (F := F) c δ d x₀ := by
    rw [FibreAut.deckAct_mul, FibreAut.deckAct_deckCharacter, ← FibreAut.app_deckAct, hd, hx]
  have h2 := (h x₀ (FibreAut.deckAct c δ d x₀)).unique key rfl
  exact mul_left_cancel (h2.trans (mul_one d).symm)

end Deck

/-! ### The doubled cover `Ÿ`: fixed fibre points -/

section Fixed
open GateADoubleCover TemperedFundamentalGroups.TateObject

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R] [Subsingleton A] [IsReduced R]
  (D : UQDoubleData O R)
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- **An automorphism fixing ANY point of the fibre of `Ÿ` lies in `Π_Ÿ`.** -/
theorem mem_piYddot_of_fixes (a b : Ω) (ha : a ^ 2 = algebraMap R Ω D.f)
    (hb : b ^ 2 = algebraMap R Ω D.g) (hab : a * b = algebraMap R Ω D.yy)
    (α : temperedPi1 O R A V hV) (x : (tempFibre O R A V hV).obj (Yddot (A := A) D))
    (hx : α.app _ x = x) : α ∈ piYddot (A := A) D V hV a b ha hb hab := by
  rw [piYddot, MonoidHom.mem_ker]
  exact deckCharacter_eq_one_of_fixes _ _ _ _ α x hx

/-- The fibre point of `Ÿ` on sheet `0` over a geometric point `t` of the two-chart cover. -/
def fibrePt (t : (level' (A := A) D).B →ₐ[R] Ω) :
    (tempFibre O R A V hV).obj (Yddot (A := A) D) :=
  ⟦⟨(t, ⟨((level₂ (A := A) D).sp V hV t, 0), Set.mem_univ _⟩), rfl⟩⟧

/-- A decomposition-group element that fixes `t` fixes its fibre point. -/
theorem galoisFibre_fibrePt (t : (level' (A := A) D).B →ₐ[R] Ω) (σ : Ω ≃ₐ[R] Ω)
    (hσ : σ ∈ decompositionGroup R V) (ht : (σ : Ω →ₐ[R] Ω).comp t = t) :
    TempObj.galoisFibre hV (Yddot (A := A) D) σ hσ (fibrePt D V hV t) = fibrePt D V hV t := by
  change Quotient.mk _ (TempObj.preGalois hV _ σ hσ _) = _
  congr 1
  apply Subtype.ext
  exact Prod.ext ht rfl

omit [IsReduced R] [Algebra K Ω] [IsScalarTower K R Ω] in
/-- The geometric point with chart roots `a`, `b` is fixed by every `σ` fixing `a` and `b`. -/
theorem lift_fixed (a b : Ω) (ha : a ^ 2 = algebraMap R Ω D.f)
    (hb : b ^ 2 = algebraMap R Ω D.g) (hab : a * b = algebraMap R Ω D.yy)
    (σ : Ω ≃ₐ[R] Ω) (h1 : σ a = a) (h2 : σ b = b) :
    (σ : Ω →ₐ[R] Ω).comp (t₀ (A := A) D a b ha hb hab) = t₀ (A := A) D a b ha hb hab := by
  apply UnramifiedQuadraticCover.hom_ext
  · change σ (UnramifiedQuadraticCover.lift D.f D.g D.yy a b ha hb hab _) = _
    rw [UnramifiedQuadraticCover.lift_s]
    exact h1.trans (UnramifiedQuadraticCover.lift_s D.f D.g D.yy a b ha hb hab).symm
  · change σ (UnramifiedQuadraticCover.lift D.f D.g D.yy a b ha hb hab _) = _
    rw [UnramifiedQuadraticCover.lift_t]
    exact h2.trans (UnramifiedQuadraticCover.lift_t D.f D.g D.yy a b ha hb hab).symm

end Fixed

/-! ### Presentation layer: presentations equal to the original Galois presentation -/

section Pres
open Iut.Anabelian Iut.Anabelian.Genuine GateAGraphCharacter GateADoubleOriginal
attribute [local instance low] Classical.propDecidable

variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]
  (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point)
  (T : TateForm (canonicalValuationSubring k) E) (e d : k)
  (hP : (T.C • E).toAffine.Equation e d)
  (hT : 2 * d + (T.C • E).a₁ * e + (T.C • E).a₃ = 0)

/-- The object `Ÿ` on a presentation equal to the original one. -/
def presYddot (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    TempObj (canonicalValuationSubring k) Y.R Y.A := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact GateADoubleCover.Yddot (A := (Genuine.orbifold E ℓ M false).A) (uqData E ℓ M T e d hP hT)

/-- The first chart function `x − e` on a presentation equal to the original one. -/
def presF (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) : Y.R := by
  subst hY
  exact (uqData E ℓ M T e d hP hT).f

/-- The second chart function on a presentation equal to the original one. -/
def presG (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) : Y.R := by
  subst hY
  exact (uqData E ℓ M T e d hP hT).g

/-- `y'` on a presentation equal to the original one. -/
def presYY (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) : Y.R := by
  subst hY
  exact (uqData E ℓ M T e d hP hT).yy

/-- The generic `x` (coordinate of the ORIGINAL model) on a presentation equal to the original one. -/
def presXG (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) : Y.R := by
  subst hY
  exact xR E (galoisData E ℓ M false).L (xG_yG_mem_geomField E ℓ M).1

/-- `presXG` is the cast of the generic `x` along `hY`. -/
theorem presXG_eq_cast (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    presXG E ℓ M Y hY =
      cast (congrArg AffineOrbifold.R hY).symm
        (xR E (galoisData E ℓ M false).L (xG_yG_mem_geomField E ℓ M).1) := by
  subst hY
  rfl

/-- **The first chart function is `u⁻²(x − r) − e`**, with `x` the generic coordinate of the
ORIGINAL model and `(u, r, s, t)` the model change of the Tate form. -/
theorem presF_eq (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    presF E ℓ M T e d hP hT Y hY =
      algebraMap k Y.R ((T.C.u⁻¹ : kˣ) : k) ^ 2 * (presXG E ℓ M Y hY - algebraMap k Y.R T.C.r) -
        algebraMap k Y.R e := by
  subst hY
  rfl

/-- `y'² = f g` on the presentation. -/
theorem presYY_sq (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    presYY E ℓ M T e d hP hT Y hY ^ 2 =
      presF E ℓ M T e d hP hT Y hY * presG E ℓ M T e d hP hT Y hY := by
  subst hY
  exact (uqData E ℓ M T e d hP hT).rel

/-- **Membership in the doubled subgroup from ONE fixed fibre point** (any point, no base-point
choice). -/
theorem mem_presPiYddot_of_fixes (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false)
    (α : Y.canonicalTemperedPi1)
    (x : (tempFibre (canonicalValuationSubring k) Y.R Y.A (Y.V _) (Y.V_comap _)).obj
      (presYddot E ℓ M T e d hP hT Y hY))
    (hx : α.app _ x = x) : α ∈ presPiYddot E ℓ M T e d hP hT Y hY := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact mem_piYddot_of_fixes (A := (Genuine.orbifold E ℓ M false).A) (uqData E ℓ M T e d hP hT)
    _ _ _ _ _ _ _ α x hx

/-- **A rational point of the two-chart cover gives a Galois-fixed fibre point of `Ÿ`**, for an
arbitrary geometric-point field `Ω'` over the presentation. -/
theorem exists_fixed_presFibre (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false)
    {Ω' : Type u} [Field Ω'] [Algebra k Ω'] [Algebra Y.R Ω'] [IsScalarTower k Y.R Ω']
    (V' : ValuationSubring Ω')
    (hV' : V'.comap (algebraMap k Ω') = canonicalValuationSubring k) (a b : Ω')
    (ha : a ^ 2 = algebraMap Y.R Ω' (presF E ℓ M T e d hP hT Y hY))
    (hb : b ^ 2 = algebraMap Y.R Ω' (presG E ℓ M T e d hP hT Y hY))
    (hab : a * b = algebraMap Y.R Ω' (presYY E ℓ M T e d hP hT Y hY)) :
    ∃ x : (tempFibre (canonicalValuationSubring k) Y.R Y.A V' hV').obj
        (presYddot E ℓ M T e d hP hT Y hY),
      ∀ (σ : Ω' ≃ₐ[Y.R] Ω') (hσ : σ ∈ decompositionGroup Y.R V'), σ a = a → σ b = b →
        TempObj.galoisFibre hV' _ σ hσ x = x := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact ⟨fibrePt (A := (Genuine.orbifold E ℓ M false).A) (uqData E ℓ M T e d hP hT) V' hV'
      (GateADoubleCover.t₀ (A := (Genuine.orbifold E ℓ M false).A) (uqData E ℓ M T e d hP hT)
        a b ha hb hab),
    fun σ hσ h1 h2 => galoisFibre_fibrePt _ _ _ _ σ hσ (lift_fixed _ a b ha hb hab σ h1 h2)⟩

end Pres

end Iut.SourceFaithful.GateAPointFixed

#print axioms Iut.SourceFaithful.GateAPointFixed.deckCharacter_eq_one_of_fixes
#print axioms Iut.SourceFaithful.GateAPointFixed.mem_presPiYddot_of_fixes
#print axioms Iut.SourceFaithful.GateAPointFixed.exists_fixed_presFibre
