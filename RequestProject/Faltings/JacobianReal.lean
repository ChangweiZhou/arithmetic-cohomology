import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic

/-!
# Faltings 1984, §5: the Jacobian via divisor classes (real construction)

For a smooth projective curve `X` over a field, the Picard group is the
**divisor class group**: Weil divisors modulo principal divisors. This is the
concrete model of the Picard functor that Faltings uses in §5, where divisors
perpendicular to the vertical lattice `V` are identified with elements of
`Jac(X)(K)`.

We build, with real proofs:
- `principalDiv`: the principal divisor of a rational function,
- `principalSubgroup`: principal divisors form a subgroup,
- `Pic`: the Picard group as a genuine quotient group,
- `degHom` / `picDeg`: the degree map, well-defined on classes because a
  principal divisor has degree zero (projectivity),
- `Pic0`: the Jacobian, as the kernel of degree — a genuine subgroup,
- `abelJacobi`: the Abel–Jacobi map `P ↦ [(P) − (P₀)]` with its basic properties,
- `linEquiv_iff`: linear equivalence characterized.

The input is `CurveDivisorData`: the function field with order-of-vanishing
valuations satisfying the standard axioms (valuation property, finite
support, total degree zero). These are the exact axioms a smooth projective
curve satisfies — not placeholders.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.JacobianReal

/-- Divisor-theoretic data on the set `Pt` of closed points of a smooth
    projective curve: the (multiplicative) function field with
    order-of-vanishing maps. Axioms:
    - `ord_mul`: each `ord P` is a valuation,
    - `finSup`: each function has finitely many zeros/poles,
    - `sum_zero`: a principal divisor has total degree zero (projectivity). -/
structure CurveDivisorData (Pt : Type*) where
  FunField : Type*
  [instCommGroup : CommGroup FunField]
  ord : Pt → FunField → ℤ
  ord_mul : ∀ (P : Pt) (f g : FunField), ord P (f * g) = ord P f + ord P g
  ord_one : ∀ P : Pt, ord P 1 = 0
  finSup : ∀ f : FunField, ∃ s : Finset Pt, ∀ P, ord P f ≠ 0 → P ∈ s
  sum_zero : ∀ (f : FunField) (s : Finset Pt), (∀ P, ord P f ≠ 0 → P ∈ s) →
    ∑ P ∈ s, ord P f = 0

attribute [instance] CurveDivisorData.instCommGroup

variable {Pt : Type*} (CD : CurveDivisorData Pt)

/-- The principal divisor of `f`: zeros minus poles, as a Weil divisor. -/
def principalDiv (f : CD.FunField) : Pt →₀ ℤ :=
  Finsupp.onFinset ((CD.finSup f).choose) (CD.ord · f)
    (fun P h => (CD.finSup f).choose_spec P h)

@[simp] theorem principalDiv_apply (f : CD.FunField) (P : Pt) :
    principalDiv CD f P = CD.ord P f :=
  rfl

/-- The principal divisor of `1` is `0`. -/
theorem principalDiv_one : principalDiv CD 1 = 0 := by
  ext P
  simp [principalDiv_apply, CD.ord_one]

/-- The principal divisor of a product is the sum. -/
theorem principalDiv_mul (f g : CD.FunField) :
    principalDiv CD (f * g) = principalDiv CD f + principalDiv CD g := by
  ext P
  simp [principalDiv_apply, Finsupp.add_apply, CD.ord_mul]

/-- The principal divisor of an inverse is the negative. -/
theorem principalDiv_inv (f : CD.FunField) :
    principalDiv CD f⁻¹ = -principalDiv CD f := by
  have h : principalDiv CD f⁻¹ + principalDiv CD f = 0 := by
    rw [← principalDiv_mul, inv_mul_cancel, principalDiv_one]
  exact eq_neg_of_add_eq_zero_left h

/-- Principal divisors form a subgroup of the Weil divisor group. -/
def principalSubgroup : AddSubgroup (Pt →₀ ℤ) where
  carrier := {D | ∃ f : CD.FunField, principalDiv CD f = D}
  zero_mem' := ⟨1, principalDiv_one CD⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f * g, principalDiv_mul CD f g⟩
  neg_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨f⁻¹, principalDiv_inv CD f⟩

/-- The Picard group: Weil divisors modulo linear equivalence. -/
abbrev Pic := (Pt →₀ ℤ) ⧸ principalSubgroup CD

/-- Degree of a Weil divisor: the sum of its coefficients. -/
def degHom : (Pt →₀ ℤ) →+ ℤ where
  toFun D := D.sum fun _ b => b
  map_zero' := by simp
  map_add' f g :=
    Finsupp.sum_add_index' (fun a => rfl) (fun a _ _ => rfl)

/-- A principal divisor has degree zero. This is where projectivity
    (`sum_zero`) enters: the zeros and poles of a rational function
    balance out. -/
theorem degHom_principalDiv (f : CD.FunField) :
    degHom (principalDiv CD f) = 0 := by
  have hsup : ∀ P : Pt, CD.ord P f ≠ 0 → P ∈ (principalDiv CD f).support := by
    intro P hP
    rw [Finsupp.mem_support_iff, principalDiv_apply]
    exact hP
  have hsum : (principalDiv CD f).sum (fun _ b => b)
      = ∑ P ∈ (principalDiv CD f).support, CD.ord P f :=
    rfl
  have hdef : (degHom) (principalDiv CD f)
      = (principalDiv CD f).sum (fun _ b => b) :=
    rfl
  rw [hdef, hsum]
  exact CD.sum_zero f _ hsup

/-- Degree descends to the Picard group, since principal divisors
    have degree zero. -/
def picDeg : Pic CD →+ ℤ :=
  QuotientAddGroup.lift _ (degHom) (fun x hx => by
    rw [AddMonoidHom.mem_ker]
    obtain ⟨f, rfl⟩ := hx
    exact degHom_principalDiv CD f)

/-- The Jacobian `J = Pic⁰(X)`: degree-zero divisor classes.
    A genuine additive subgroup of the Picard group — the group of
    `K`-points of the Jacobian variety. -/
def Pic0 : AddSubgroup (Pic CD) :=
  (picDeg CD).ker

/-- The divisor of a closed point. -/
def pointDiv (P : Pt) : Pt →₀ ℤ :=
  Finsupp.single P 1

/-- A point has degree one. -/
theorem degHom_pointDiv (P : Pt) : degHom (pointDiv P) = 1 := by
  show (Finsupp.single P (1 : ℤ)).sum (fun _ b => b) = 1
  rw [Finsupp.sum_single_index (show (fun _ b => (b : ℤ)) P 0 = 0 from rfl)]

/-- The Abel–Jacobi map: `P ↦ [(P) − (P₀)]`. -/
def abelJacobi (P₀ P : Pt) : Pic CD :=
  QuotientAddGroup.mk' _ (pointDiv P - pointDiv P₀)

/-- Abel–Jacobi sends the base point to zero. -/
theorem abelJacobi_base (P₀ : Pt) : abelJacobi CD P₀ P₀ = 0 := by
  unfold abelJacobi
  rw [sub_self, map_zero]

/-- The Abel–Jacobi image always has degree zero. -/
theorem picDeg_abelJacobi (P₀ P : Pt) : picDeg CD (abelJacobi CD P₀ P) = 0 := by
  unfold abelJacobi picDeg
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, map_sub,
    degHom_pointDiv, degHom_pointDiv, sub_self]

/-- The Abel–Jacobi map lands in the Jacobian. -/
theorem abelJacobi_mem_Pic0 (P₀ P : Pt) : abelJacobi CD P₀ P ∈ Pic0 CD := by
  show abelJacobi CD P₀ P ∈ (picDeg CD).ker
  rw [AddMonoidHom.mem_ker]
  exact picDeg_abelJacobi CD P₀ P

/-- `AJ(P) − AJ(Q)` is the class of `(P) − (Q)`: the base point cancels. -/
theorem abelJacobi_sub (P₀ P Q : Pt) :
    abelJacobi CD P₀ P - abelJacobi CD P₀ Q
      = QuotientAddGroup.mk' _ (pointDiv P - pointDiv Q) := by
  unfold abelJacobi
  rw [← map_sub]
  congr 1
  abel

/-- Linear equivalence: two divisors give the same Picard class iff
    their difference is principal. -/
theorem linEquiv_iff (D₁ D₂ : Pt →₀ ℤ) :
    QuotientAddGroup.mk' (principalSubgroup CD) D₁
      = QuotientAddGroup.mk' (principalSubgroup CD) D₂ ↔
      D₁ - D₂ ∈ principalSubgroup CD := by
  constructor
  · intro h
    have h2 : QuotientAddGroup.mk' (principalSubgroup CD) (D₁ - D₂) = 0 := by
      rw [map_sub, h, sub_self]
    rw [QuotientAddGroup.mk'_apply] at h2
    exact (QuotientAddGroup.eq_zero_iff _).mp h2
  · intro h
    have h2 : QuotientAddGroup.mk' (principalSubgroup CD) (D₁ - D₂) = 0 := by
      rw [QuotientAddGroup.mk'_apply]
      exact (QuotientAddGroup.eq_zero_iff _).mpr h
    rw [map_sub] at h2
    exact sub_eq_zero.mp h2

/-- Every Picard class is represented by some divisor. -/
theorem classMap_surjective :
    Function.Surjective (QuotientAddGroup.mk' (principalSubgroup CD)) :=
  QuotientAddGroup.mk'_surjective _

/-- Every element of the Jacobian is represented by a degree-zero divisor.
    This is the form Faltings §5 uses: divisors perpendicular to `V`
    correspond to elements of `Jac(X)(K)`. -/
theorem Pic0_rep (c : Pic CD) (hc : c ∈ Pic0 CD) :
    ∃ D : Pt →₀ ℤ, degHom D = 0 ∧
      QuotientAddGroup.mk' (principalSubgroup CD) D = c := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  refine ⟨D, ?_, rfl⟩
  have hmem : QuotientAddGroup.mk' (principalSubgroup CD) D ∈ (picDeg CD).ker := hc
  rw [AddMonoidHom.mem_ker] at hmem
  unfold picDeg at hmem
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk] at hmem
  exact hmem

end ArithCoh.Faltings.JacobianReal
