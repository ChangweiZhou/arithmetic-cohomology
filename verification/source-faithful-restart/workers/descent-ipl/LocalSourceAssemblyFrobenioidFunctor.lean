import LocalSourceAssemblyPostField
import ActualOrbitTransport

/-!
# The actual Frobenioid functor of one finite field-pair arrow

The fields, valuations and entire connected-cover categories are original.
The map on EVERY fixed prequotient rational-function group is the SAME
field-pair map. Its norm/divisor preservation and all pullback squares are
proved. Divisors and Frobenius degrees retain their actual values.

This constructs a functor, not yet its categorical equivalence or comparison
with an independently supplied categorical post-arrow. It does not assert
that a general Frobenioid equivalence is induced by a ring map. Full source
poly-isomorphism and strictly-Belyi reconstruction remain separate.
UNVERIFIED draft, no compiler process started for this module.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyFrobenioidFunctor

open CategoryTheory Iut.Frobenioid
open ActualGaloisUnits

variable (p : Nat.Primes)
  (Kpre Ksucc : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] Kpre] [FiniteDimensional ℚ_[p] Ksucc]
  (c : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
  (ground : ∀ x : PadicAlgCl p, x ∈ Kpre ↔ c x ∈ Ksucc)

/-- Norm preservation is forced by the actual Qp structure. -/
theorem field_norm (x : PadicAlgCl p) : ‖c x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv c x).symm

/-- Actual original rational functions, before the own-unit torsion quotient. -/
def rationalMap : PAdicGalois.Mul p ≃+ PAdicGalois.Mul p :=
  (Units.mapEquiv c.toMulEquiv).toAdditive

theorem rationalMap_ord (x : PAdicGalois.Mul p) :
    PAdicGalois.ord p (rationalMap p c x) = PAdicGalois.ord p x := by
  change -Real.logb p ‖c (x.toMul : PadicAlgCl p)‖ =
    -Real.logb p ‖(x.toMul : PadicAlgCl p)‖
  rw [field_norm]

theorem rationalMap_galois (sigma : PAdicGalois.GK p Kpre)
    (x : PAdicGalois.Mul p) :
    rationalMap p c (sigma • x) =
      LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground sigma •
        rationalMap p c x := by
  apply Additive.toMul.injective
  apply Units.ext
  exact LocalSourceAssemblyPostField.galoisMap_equivariant p Kpre Ksucc c ground
    sigma (x.toMul : PadicAlgCl p)

/-- Every original open subgroup and every genuine covering arrow is kept. -/
def baseFunctor : OrbitObj (PAdicGalois.GK p Kpre) ⥤
    OrbitObj (PAdicGalois.GK p Ksucc) :=
  ActualOrbitTransport.functor
    (LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground)

variable (Γ : AddSubgroup ℝ)

/-- The same field map on the actual fixed rational functions of EACH cover. -/
def fixedFunctionMap (A : OrbitObj (PAdicGalois.GK p Kpre)) :
    (bGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ).obj A →+
    (bGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ).obj
        ((baseFunctor p Kpre Ksucc c ground).obj A) where
  toFun x := ⟨rationalMap p c x.val, by
    change PAdicGalois.ord p (rationalMap p c x.val) ∈ Γ
    rw [rationalMap_ord p c x.val]
    exact x.property.1,
    by
      intro tau htau
      obtain ⟨sigma, hsigma, rfl⟩ := htau
      change LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground sigma •
        rationalMap p c x.val = rationalMap p c x.val
      rw [← rationalMap_galois p Kpre Ksucc c ground sigma x.val,
        x.property.2 sigma hsigma]⟩
  map_zero' := Subtype.ext ((rationalMap p c).map_zero)
  map_add' x y := Subtype.ext ((rationalMap p c).map_add x.val y.val)

theorem fixedFunctionMap_div (A : OrbitObj (PAdicGalois.GK p Kpre))
    (x : (bGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ).obj A) :
    (divGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ).app _
        (fixedFunctionMap p Kpre Ksucc c ground Γ A x) =
    (divGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ).app A x :=
  Subtype.ext (rationalMap_ord p c x.val)

/-- A transported orbit representative need not equal the independently
chosen target representative. They agree modulo the ACTUAL target subgroup. -/
theorem transported_rep {A B : OrbitObj (PAdicGalois.GK p Kpre)} (f : A ⟶ B) :
    (OrbitHom.rep ((baseFunctor p Kpre Ksucc c ground).map f))⁻¹ *
      LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground (OrbitHom.rep f) ∈
        ((baseFunctor p Kpre Ksucc c ground).obj B).H := by
  apply QuotientGroup.eq.mp
  rw [OrbitHom.mk_rep]
  change ActualOrbitTransport.quotientEquiv
      (LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground) B
      (f.toFun ((ActualOrbitTransport.quotientEquiv
        (LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground) A).symm
          (QuotientGroup.mk 1))) = _
  have h_one :
      (ActualOrbitTransport.quotientEquiv
        (LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground) A).symm
          (QuotientGroup.mk 1) = QuotientGroup.mk 1 := by
    apply (ActualOrbitTransport.quotientEquiv
      (LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground) A).injective
    rw [Equiv.apply_symm_apply, ActualOrbitTransport.quotientEquiv_mk, map_one]
  rw [h_one, ← OrbitHom.mk_rep, ActualOrbitTransport.quotientEquiv_mk]
  rfl

/-- Pullback naturality on EVERY original cover arrow. The representative
ambiguity is discharged by actual fixedness, not silently cancelled. -/
theorem fixedFunctionMap_natural
    {A B : OrbitObj (PAdicGalois.GK p Kpre)} (f : A ⟶ B)
    (x : (bGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ).obj B) :
    fixedFunctionMap p Kpre Ksucc c ground Γ A
      ((bGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
        (PAdicGalois.ord_smul p Kpre) Γ).pb f x) =
    (bGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ).pb
        ((baseFunctor p Kpre Ksucc c ground).map f)
        (fixedFunctionMap p Kpre Ksucc c ground Γ B x) := by
  apply Subtype.ext
  change rationalMap p c (OrbitHom.rep f • x.val) =
    OrbitHom.rep ((baseFunctor p Kpre Ksucc c ground).map f) • rationalMap p c x.val
  rw [rationalMap_galois p Kpre Ksucc c ground (OrbitHom.rep f) x.val]
  exact fixed_smul_eq_of_mem _
    (fixedFunctionMap p Kpre Ksucc c ground Γ B x).property
    (transported_rep p Kpre Ksucc c ground f)

/-- The actual arithmetic functor; no Frobenius degree, divisor or original
rational function is dropped. -/
def functor : PAdicGalois.GFrob p Kpre Γ ⥤ PAdicGalois.GFrob p Ksucc Γ where
  obj X := ⟨(baseFunctor p Kpre Ksucc c ground).obj X.base, X.α⟩
  map {X Y} f :=
    { deg := f.deg
      base := (baseFunctor p Kpre Ksucc c ground).map f.base
      div := f.div
      div_mem := f.div_mem
      u := fixedFunctionMap p Kpre Ksucc c ground Γ X.base f.u
      rel := by
        rw [fixedFunctionMap_div]
        exact f.rel }
  map_id X := by
    apply Model.hom_ext
    · rfl
    · exact (baseFunctor p Kpre Ksucc c ground).map_id X.base
    · rfl
    · exact map_zero (fixedFunctionMap p Kpre Ksucc c ground Γ X.base)
  map_comp {X Y Z} f g := by
    apply Model.hom_ext
    · rfl
    · exact (baseFunctor p Kpre Ksucc c ground).map_comp f.base g.base
    · rfl
    · change fixedFunctionMap p Kpre Ksucc c ground Γ X.base
        ((bGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
          (PAdicGalois.ord_smul p Kpre) Γ).pb f.base g.u +
          (g.deg : ℕ) • f.u) =
        (bGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
          (PAdicGalois.ord_smul p Ksucc) Γ).pb
          ((baseFunctor p Kpre Ksucc c ground).map f.base)
            (fixedFunctionMap p Kpre Ksucc c ground Γ Y.base g.u) +
              (g.deg : ℕ) • fixedFunctionMap p Kpre Ksucc c ground Γ X.base f.u
      exact ((fixedFunctionMap p Kpre Ksucc c ground Γ X.base).map_add _ _).trans
        (congrArg₂ (· + ·)
          (fixedFunctionMap_natural p Kpre Ksucc c ground Γ f.base g.u)
          (map_nsmul (fixedFunctionMap p Kpre Ksucc c ground Γ X.base) (g.deg : ℕ) f.u))

end Iut.SourceFaithful.LocalSourceAssemblyFrobenioidFunctor

#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidFunctor.rationalMap_ord
#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidFunctor.rationalMap_galois
#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidFunctor.transported_rep
#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidFunctor.fixedFunctionMap_natural
#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidFunctor.functor
