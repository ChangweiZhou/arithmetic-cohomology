import ActualGaloisMuFrobenioid
import ActualLocalUnitSystem
import Mathlib.Analysis.Normed.Field.TransferInstance
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The actual tautological logarithmic field on the unit perfection

Source: AbsTopIII Definition3.1(i),(iv), pp66,68; IUT III Definition1.1(i),
pp23-24 and Proposition1.2(ii),(vi), pp30-32.

The carrier is the actual closure-unit group modulo its own full torsion.
The source's native analytic logarithm gives this actual perfection a FIELD
structure; its additive law is the original quotient multiplication. This
is not a new copy of the original field carrying an arbitrary link map.

The exact analytic logarithm theorem is explicitly a scoped INPUT below:
NativeLogarithm. No instance/existence theorem for that input is asserted.
Its power-series graph on actual principal units pins it to the genuine
analytic logarithm; the input is NOT SHE, all-log compatibility, engulfment,
a hull bound or an arbitrary comparison map. All constructions/theorems
below remain conditional on that named genuine upstream analytic input.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Iut.SourceFaithful.ActualTautologicalLogFrobenioid

open Iut.Frobenioid CategoryTheory Filter Topology
open ActualGaloisUnits ActualLocalUnitSystem

variable (p : ℕ) [Fact p.Prime]

/-- Actual analytic logarithm series term in the spectral-norm closure. -/
def nativeLogTerm (u : UnitsBar p) (n : ℕ) : PadicAlgCl p :=
  (-1) ^ n * ((((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) - 1) ^ (n + 1)) / (n + 1)

/-- EXACT scoped upstream content of AbsTopIII3.1(i),(iv): the native
analytic logarithm is a Galois-equivariant additive isomorphism from the
actual unit perfection. No existence instance is installed here. -/
structure NativeLogarithm where
  log : Additive (UnitsModTorsion p) ≃+ PadicAlgCl p
  principal_series : ∀ u : UnitsBar p,
    ‖(((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)) - 1‖ < 1 →
      HasSum (nativeLogTerm p u) (log (Additive.ofMul (quotientMap p u)))
  galois : ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (σ : GK p K) (x : UnitsModTorsion p),
    log (Additive.ofMul (σ • x)) = σ (log (Additive.ofMul x))
  stage_continuous : ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (E : FiniteExtension p K), Continuous (fun u : StageUnits p K E =>
      log (Additive.ofMul (quotientMap p (unitEmbedding p K E u))))

variable {p}

/-- Source log(†F)'s carrier is the ACTUAL unit perfection, not Ω again. -/
def LogField (_L : NativeLogarithm p) := Additive (UnitsModTorsion p)

instance logField_normedField (L : NativeLogarithm p) : NormedField (LogField L) :=
  L.log.toEquiv.normedField

/-- The analytic logarithm, now the defining field isomorphism of the
source logarithmic field. -/
def logFieldEquiv (L : NativeLogarithm p) : LogField L ≃+* PadicAlgCl p :=
  L.log.toEquiv.ringEquiv

/-- The actual quotient class of a unit is its tautological logarithmic
image; the logarithmic field operations are supplied above, not assumed. -/
def tautologicalLog (L : NativeLogarithm p) (u : UnitsBar p) : LogField L :=
  Additive.ofMul (quotientMap p u)

@[simp] theorem logFieldEquiv_tautological (L : NativeLogarithm p) (u : UnitsBar p) :
    logFieldEquiv L (tautologicalLog L u) = L.log (Additive.ofMul (quotientMap p u)) := rfl

/-- The genuine logarithmic addition IS multiplication of source unit classes. -/
theorem logField_add (L : NativeLogarithm p) (x y : LogField L) :
    x + y = Additive.ofMul (x.toMul * y.toMul) := by
  apply (logFieldEquiv L).injective
  change L.log (L.log.symm (L.log x + L.log y)) =
    L.log (Additive.ofMul (x.toMul * y.toMul))
  rw [L.log.apply_symm_apply]
  exact (L.log.map_add x y).symm

/-- Thus the tautological log-link converts actual multiplication to
addition in its genuinely constructed codomain. -/
theorem tautologicalLog_mul (L : NativeLogarithm p) (u v : UnitsBar p) :
    tautologicalLog L (u * v) = tautologicalLog L u + tautologicalLog L v := by
  rw [logField_add]
  exact congrArg Additive.ofMul (map_mul (quotientMap p) u v)

/-- The canonical unit map as a homomorphism into the logarithmic field. -/
def tautologicalLogHom (L : NativeLogarithm p) : Additive (UnitsBar p) →+ LogField L where
  toFun u := tautologicalLog L u.toMul
  map_zero' := by
    apply (logFieldEquiv L).injective
    rw [(logFieldEquiv L).map_zero]
    change L.log (Additive.ofMul (quotientMap p 1)) = 0
    rw [map_one]
    exact L.log.map_zero
  map_add' u v := tautologicalLog_mul L u.toMul v.toMul

/-- The logarithm kills exactly the full actual roots-of-unity subgroup. -/
theorem tautologicalLog_eq_zero_iff (L : NativeLogarithm p) (u : UnitsBar p) :
    tautologicalLog L u = 0 ↔ u ∈ CommGroup.torsion (UnitsBar p) := by
  have hzero : (0 : LogField L) = Additive.ofMul (1 : UnitsModTorsion p) := by
    apply (logFieldEquiv L).injective
    rw [(logFieldEquiv L).map_zero]
    exact L.log.map_zero.symm
  rw [hzero]
  change quotientMap p u = 1 ↔ _
  exact QuotientGroup.eq_one_iff u

/-- The genuine unit perfection is the whole additive logarithmic field. -/
theorem tautologicalLog_surjective (L : NativeLogarithm p) :
    Function.Surjective (tautologicalLog L) := by
  intro x
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toMul
  exact ⟨u, hu⟩

/-- The actual analytic series is retained by the tautological construction. -/
theorem tautologicalLog_series (L : NativeLogarithm p) (u : UnitsBar p)
    (hu : ‖(((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)) - 1‖ < 1) :
    HasSum (nativeLogTerm p u) (logFieldEquiv L (tautologicalLog L u)) :=
  L.principal_series u hu

/-- The actual GK ring action on the log field is induced by native log. -/
def logarithmicGalois (L : NativeLogarithm p)
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : GK p K) :
    LogField L ≃+* LogField L :=
  (logFieldEquiv L).trans (σ.toRingEquiv.trans (logFieldEquiv L).symm)

/-- This ring action is the ORIGINAL quotient-unit action, not a new action
chosen to make the diagram commute. The genuine upstream equivariance is
used at exactly this point. -/
theorem logarithmicGalois_apply (L : NativeLogarithm p)
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : GK p K) (x : LogField L) :
    logarithmicGalois L σ x = Additive.ofMul (σ • x.toMul) := by
  apply (logFieldEquiv L).injective
  change L.log (L.log.symm (σ (L.log x))) = L.log (Additive.ofMul (σ • x.toMul))
  rw [L.log.apply_symm_apply, L.galois]
  rfl

/-- Genuine tautological logarithm/Galois compatibility on the raw units. -/
theorem tautologicalLog_galois (L : NativeLogarithm p)
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : GK p K) (u : UnitsBar p) :
    tautologicalLog L (σ • u) = logarithmicGalois L σ (tautologicalLog L u) := by
  rw [logarithmicGalois_apply]
  exact congrArg Additive.ofMul (quotientMap_equivariant K σ u)

/-- Fixed PREQUOTIENT unit-image lattice, embedded in the actual log field.
No equality with postquotient invariants is introduced. -/
def logPreShell (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (H : Subgroup (GK p K)) :
    AddSubgroup (LogField L) where
  carrier := {x | x.toMul ∈ invariantLattice K H}
  zero_mem' := by
    change (L.log.symm 0).toMul ∈ invariantLattice K H
    rw [show L.log.symm 0 = 0 from L.log.symm.map_zero]
    exact (invariantLattice K H).one_mem
  add_mem' {x y} hx hy := by
    rw [logField_add]
    exact (invariantLattice K H).mul_mem hx hy
  neg_mem' {x} hx := by
    have he : (-x : LogField L) = Additive.ofMul x.toMul⁻¹ := by
      apply (logFieldEquiv L).injective
      rw [(logFieldEquiv L).map_neg]
      exact (L.log.map_neg x).symm
    rw [he]
    exact (invariantLattice K H).inv_mem hx

/-- The pre-log-shell is EXACTLY the image of actual prequotient H-fixed
units, rather than every H-invariant class of the ambient quotient. -/
theorem mem_logPreShell (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (H : Subgroup (GK p K)) (x : LogField L) :
    x ∈ logPreShell L K H ↔ ∃ u : UnitsBar p,
      (∀ σ ∈ H, σ • u = u) ∧ tautologicalLog L u = x := by
  change (∃ u, (∀ σ ∈ H, σ • u = u) ∧ quotientMap p u = x.toMul) ↔ _
  rfl

/-- The genuine finite-stage analytic image remains a continuous map. -/
theorem stage_nativeLog_continuous (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (E : FiniteExtension p K) :
    Continuous (fun u : StageUnits p K E =>
      logFieldEquiv L (tautologicalLog L (unitEmbedding p K E u))) :=
  L.stage_continuous K E


/-- Actual source-unit elements attain every particular nonzero q value in
the analytic codomain. This is the genuine unit/value mixing of the log
relation, not Galois transport of a q parameter. -/
theorem exists_unit_log_eq (L : NativeLogarithm p) (q : (PadicAlgCl p)ˣ) :
    ∃ u : UnitsBar p, logFieldEquiv L (tautologicalLog L u) = (q : PadicAlgCl p) := by
  obtain ⟨x, hx⟩ := L.log.surjective (q : PadicAlgCl p)
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toMul
  refine ⟨u, ?_⟩
  change L.log (Additive.ofMul (quotientMap p u)) = (q : PadicAlgCl p)
  rw [show Additive.ofMul (quotientMap p u) = x from hu]
  exact hx

/-- Rational functions in the actual newly constructed logarithmic field. -/
abbrev LogRational (L : NativeLogarithm p) := Additive (LogField L)ˣ

/-- The genuine defining field isomorphism induces the actual rational
function isomorphism; no arbitrary container scaling is used. -/
def logRationalEquiv (L : NativeLogarithm p) : LogRational L ≃+ PAdicGalois.Mul p :=
  (Units.mapEquiv (logFieldEquiv L).toMulEquiv).toAdditive

instance logRationalAction (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    DistribMulAction (PAdicGalois.GK p K) (LogRational L) where
  smul σ x := (logRationalEquiv L).symm (σ • logRationalEquiv L x)
  one_smul x := by
    change (logRationalEquiv L).symm ((1 : PAdicGalois.GK p K) • logRationalEquiv L x) = x
    rw [one_smul, (logRationalEquiv L).symm_apply_apply]
  mul_smul σ τ x := by
    change (logRationalEquiv L).symm ((σ * τ) • logRationalEquiv L x) =
      (logRationalEquiv L).symm (σ • logRationalEquiv L
        ((logRationalEquiv L).symm (τ • logRationalEquiv L x)))
    rw [(logRationalEquiv L).apply_symm_apply, mul_smul]
  smul_zero σ := by
    change (logRationalEquiv L).symm (σ • logRationalEquiv L 0) = 0
    rw [(logRationalEquiv L).map_zero, smul_zero, (logRationalEquiv L).symm.map_zero]
  smul_add σ x y := by
    change (logRationalEquiv L).symm (σ • logRationalEquiv L (x + y)) =
      (logRationalEquiv L).symm (σ • logRationalEquiv L x) +
        (logRationalEquiv L).symm (σ • logRationalEquiv L y)
    rw [(logRationalEquiv L).map_add, smul_add, (logRationalEquiv L).symm.map_add]

/-- The actual native valuation on the reconstructed logarithmic field. -/
def logOrd (L : NativeLogarithm p) : LogRational L →+ ℝ :=
  (PAdicGalois.ord p).comp (logRationalEquiv L).toAddMonoidHom

theorem logOrd_smul (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (σ : PAdicGalois.GK p K) (x : LogRational L) : logOrd L (σ • x) = logOrd L x := by
  change PAdicGalois.ord p (logRationalEquiv L
    ((logRationalEquiv L).symm (σ • logRationalEquiv L x))) = _
  rw [(logRationalEquiv L).apply_symm_apply, PAdicGalois.ord_smul]
  rfl

/-- Source log(†F) as an actual Frobenioid over the ORIGINAL full Galois
orbit base, with the genuine logarithmic field's rational functions. -/
abbrev LogFrobenioid (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (Γ : AddSubgroup ℝ) :=
  GaloisModel (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ

theorem logFrobenioid_isFrobenioid (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (Γ : AddSubgroup ℝ) :
    IsFrobenioid (Model.toElem (constPhi (OrbitObj (PAdicGalois.GK p K)) Γ)
      (bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ)
      (divGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ)) :=
  GaloisModel.isFrobenioid _ _ _ _

/-- The actual defining logarithmic field isomorphism on each fixed
PREQUOTIENT rational-function group. -/
def logFixedFunctionMap (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (Γ : AddSubgroup ℝ)
    (A : OrbitObj (PAdicGalois.GK p K)) :
    (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Γ).obj A →+
      (bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).obj A where
  toFun x := ⟨(logRationalEquiv L).symm x.1, by
      change PAdicGalois.ord p (logRationalEquiv L ((logRationalEquiv L).symm x.1)) ∈ Γ
      rw [(logRationalEquiv L).apply_symm_apply]
      exact x.2.1,
    by
      intro σ hσ
      change (logRationalEquiv L).symm (σ •
        logRationalEquiv L ((logRationalEquiv L).symm x.1)) = (logRationalEquiv L).symm x.1
      rw [(logRationalEquiv L).apply_symm_apply, x.2.2 σ hσ]⟩
  map_zero' := Subtype.ext ((logRationalEquiv L).symm.map_zero)
  map_add' x y := Subtype.ext ((logRationalEquiv L).symm.map_add _ _)

/-- The native divisor is preserved by the TRUE defining field isomorphism. -/
theorem logFixedFunctionMap_div (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (Γ : AddSubgroup ℝ)
    (A : OrbitObj (PAdicGalois.GK p K))
    (x : (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Γ).obj A) :
    (divGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).app A
      (logFixedFunctionMap L K Γ A x) =
    (divGal (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Γ).app A x := by
  apply Subtype.ext
  exact congrArg (PAdicGalois.ord p) ((logRationalEquiv L).apply_symm_apply x.1)

/-- Every original Galois-cover pullback is retained. -/
theorem logFixedFunctionMap_natural (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (Γ : AddSubgroup ℝ)
    {A B : OrbitObj (PAdicGalois.GK p K)} (f : A ⟶ B)
    (x : (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Γ).obj B) :
    logFixedFunctionMap L K Γ A
      ((bGal (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Γ).pb f x) =
    (bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).pb f
      (logFixedFunctionMap L K Γ B x) := by
  apply Subtype.ext
  change (logRationalEquiv L).symm (OrbitHom.rep f • x.1) =
    (logRationalEquiv L).symm (OrbitHom.rep f •
      logRationalEquiv L ((logRationalEquiv L).symm x.1))
  rw [(logRationalEquiv L).apply_symm_apply]

/-- The genuine defining field isomorphism's Frobenioid functor. This is
DISTINCT from the nonlinear unit-to-log-field correspondence above. -/
def definingFieldFunctor (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (Γ : AddSubgroup ℝ) :
    PAdicGalois.GFrob p K Γ ⥤ LogFrobenioid L K Γ where
  obj X := ⟨X.base, X.α⟩
  map {X Y} f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := logFixedFunctionMap L K Γ _ f.u
      rel := by
        change (f.deg : ℕ) • X.α + f.div = _ +
          (divGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).app _
            (logFixedFunctionMap L K Γ _ f.u)
        rw [logFixedFunctionMap_div]
        exact f.rel }
  map_id X := by
    apply Model.hom_ext <;> rfl
  map_comp {X Y Z} f g := by
    apply Model.hom_ext
    · rfl
    · rfl
    · rfl
    · change logFixedFunctionMap L K Γ X.base
        ((bGal (PAdicGalois.GK p K) (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) Γ).pb f.base g.u +
          (g.deg : ℕ) • f.u) =
        (bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).pb f.base
          (logFixedFunctionMap L K Γ Y.base g.u) +
            (g.deg : ℕ) • logFixedFunctionMap L K Γ X.base f.u
      rw [map_add, map_nsmul, logFixedFunctionMap_natural]

end Iut.SourceFaithful.ActualTautologicalLogFrobenioid
