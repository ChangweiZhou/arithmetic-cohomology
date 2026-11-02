module

public import RequestProject.Geometry.P1TwistSections
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The standard-cover Čech complex of the actual sheaf `O(n)` (T10, T11)

For the actual sheaf `P1Twist R n` on `Proj R[X₀,X₁]` and the standard cover `{U₀, U₁}` we define
the Čech cochains from genuine sections,

  `Č⁰ = Γ(U₀, O(n)) × Γ(U₁, O(n))`,   `Č¹ = Γ(U₀ ⊓ U₁, O(n))`,
  `d(s, t) = t|_{U₀⊓U₁} - s|_{U₀⊓U₁}`  (`geometricCechD`),

and prove:

* **(T10)** an explicit isomorphism of cochain complexes (in `AddCommGrpCat`, degrees `0, 1`)
  between `actualStandardCech R n` and the Round-2 complex `P1Cech.cechD R R n`
  (`actualStandardCechIso`), together with its elementwise form (`actualCech_comm`);
* **(T11)** `H⁰(actual standard Čech) ≃+ P1Cech.H0 R R n` and
  `H¹(actual standard Čech) ≃+ P1Cech.H1 R R n` (`actualH0Equiv`, `actualH1Equiv`).

This is Čech cohomology of an actual sheaf for the standard cover.  It is **not** identified here
with derived-functor sheaf cohomology `Sheaf.H` (that needs affine vanishing, see the report).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory ArithCoh.Geom LaurentPolynomial

namespace ArithCoh.P1Geom

universe u

variable (R : Type u) [CommRing R]

/-- `R[x] ≃+ ℕ →₀ R` (coefficients). -/
def polyFinsupp : Polynomial R ≃+ (ℕ →₀ R) where
  toFun p := p.toFinsupp
  invFun f := ⟨f⟩
  left_inv p := by cases p; rfl
  right_inv f := rfl
  map_add' := Polynomial.toFinsupp_add

/-- `R[x,x⁻¹] = ℤ →₀ R` (coefficients). -/
def laurentFinsupp : LaurentPolynomial R ≃+ (ℤ →₀ R) :=
  { Equiv.refl _ with map_add' := fun _ _ => rfl }

/-- Actual Čech `0`-cochains of `O(n)`: `Γ(U₀, O(n)) × Γ(U₁, O(n))`. -/
abbrev actualC0 (n : ℤ) : Type u := Γ(P1Twist R n, U₀ R) × Γ(P1Twist R n, U₁ R)

/-- Actual Čech `1`-cochains of `O(n)`: `Γ(U₀ ⊓ U₁, O(n))`. -/
abbrev actualC1 (n : ℤ) : Type u := Γ(P1Twist R n, U₀ R ⊓ U₁ R)

/-- The degree-`0` comparison `Č⁰(O(n)) ≃+ P1Cech.C0 R`. -/
def cechEquiv₀ (n : ℤ) : actualC0 R n ≃+ P1Cech.C0 R :=
  AddEquiv.prodCongr ((twistSec₀ R n).trans (polyFinsupp R)) ((twistSec₁ R n).trans (polyFinsupp R))

/-- The degree-`1` comparison `Č¹(O(n)) ≃+ P1Cech.C1 R`. -/
def cechEquiv₁ (n : ℤ) : actualC1 R n ≃+ P1Cech.C1 R :=
  (twistSec₀₁ R n).trans (laurentFinsupp R)

/-- **(T10, elementwise)** The comparison maps commute with the differentials:
`cechEquiv₁ ∘ geometricCechD = P1Cech.cechD ∘ cechEquiv₀`. -/
theorem actualCech_comm (n : ℤ) (c : actualC0 R n) :
    cechEquiv₁ R n (geometricCechD R n c) = P1Cech.cechD R R n (cechEquiv₀ R n c) :=
  geometricCechD_eq_cechD R n c.1 c.2

theorem actualCech_comm' (n : ℤ) :
    (cechEquiv₁ R n).toAddMonoidHom.comp (geometricCechD R n) =
      (P1Cech.cechD R R n).toAddMonoidHom.comp (cechEquiv₀ R n).toAddMonoidHom := by
  exact AddMonoidHom.ext fun c => actualCech_comm R n c

/-! ### Two-term cochain complexes -/

/-- The cochain complex `A --d--> B` concentrated in degrees `0, 1`. -/
def twoTermComplex {A B : AddCommGrpCat.{u}} (d : A ⟶ B) : CochainComplex AddCommGrpCat.{u} ℕ :=
  CochainComplex.of (fun n => match n with
      | 0 => A
      | 1 => B
      | _ + 2 => AddCommGrpCat.of PUnit)
    (fun n => match n with
      | 0 => d
      | _ + 1 => 0)
    (fun n => match n with
      | 0 => by simp
      | _ + 1 => by simp)

/-- An isomorphism of two-term complexes from a commuting square of isomorphisms. -/
def twoTermIso {A B A' B' : AddCommGrpCat.{u}} (d : A ⟶ B) (d' : A' ⟶ B') (e₀ : A ≅ A')
    (e₁ : B ≅ B') (h : e₀.hom ≫ d' = d ≫ e₁.hom) : twoTermComplex d ≅ twoTermComplex d' :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => match n with
      | 0 => e₀
      | 1 => e₁
      | _ + 2 => Iso.refl _)
    (by
      rintro i j (rfl : i + 1 = j)
      rcases i with _ | _ | i
      · simp only [twoTermComplex, CochainComplex.of_d]
        exact h
      · erw [CochainComplex.of_d _ _ _ 1, CochainComplex.of_d _ _ _ 1]
        simp
      · simp [twoTermComplex, CochainComplex.of_d])

/-- **The actual standard Čech complex of `O(n)`**: `Γ(U₀,O(n)) × Γ(U₁,O(n)) → Γ(U₀⊓U₁,O(n))`,
built from the genuine restriction maps of the sheaf `P1Twist R n`. -/
def actualStandardCech (n : ℤ) : CochainComplex AddCommGrpCat.{u} ℕ :=
  twoTermComplex (AddCommGrpCat.ofHom (geometricCechD R n))

/-- The Round-2 explicit complex `R[x] ⊕ R[y] → R[x,x⁻¹]`, `(f,g) ↦ x^n g(x⁻¹) - f(x)`, as a
cochain complex of abelian groups. -/
def round2Cech (n : ℤ) : CochainComplex AddCommGrpCat.{u} ℕ :=
  twoTermComplex (AddCommGrpCat.ofHom (P1Cech.cechD R R n).toAddMonoidHom)

/-- **(T10) Chain isomorphism**: the standard-cover Čech complex of the actual sheaf `O(n)` is
isomorphic, as a cochain complex, to the Round-2 explicit complex `P1Cech.cechD R R n`. -/
def actualStandardCechIso (n : ℤ) : actualStandardCech R n ≅ round2Cech R n :=
  twoTermIso _ _ (cechEquiv₀ R n).toAddCommGrpIso (cechEquiv₁ R n).toAddCommGrpIso (by
    ext1
    exact AddMonoidHom.ext fun c => (actualCech_comm R n c).symm)

/-! ### Cohomology (T11) -/

/-- `H⁰` of the actual standard Čech complex of `O(n)`: `ker d`. -/
abbrev actualH0 (n : ℤ) : AddSubgroup (actualC0 R n) := (geometricCechD R n).ker

/-- `H¹` of the actual standard Čech complex of `O(n)`: `coker d`. -/
abbrev actualH1 (n : ℤ) : Type u := actualC1 R n ⧸ (geometricCechD R n).range

/-- **(T11, degree 0)** `H⁰(actual standard Čech of O(n)) ≃+ P1Cech.H0 R R n`. -/
def actualH0Equiv (n : ℤ) : actualH0 R n ≃+ P1Cech.H0 R R n where
  toFun x := ⟨cechEquiv₀ R n x, by
    rw [LinearMap.mem_ker, ← actualCech_comm, (AddMonoidHom.mem_ker).1 x.2, map_zero]⟩
  invFun y := ⟨(cechEquiv₀ R n).symm y, by
    rw [AddMonoidHom.mem_ker]
    apply (cechEquiv₁ R n).injective
    rw [actualCech_comm, AddEquiv.apply_symm_apply, map_zero]
    exact y.2⟩
  left_inv x := by ext1; simp
  right_inv y := by ext1; simp
  map_add' x y := by ext1; simp

lemma map_range_actual (n : ℤ) :
    (geometricCechD R n).range.map (cechEquiv₁ R n).toAddMonoidHom =
      (LinearMap.range (P1Cech.cechD R R n)).toAddSubgroup := by
  ext y
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup,
    LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨cechEquiv₀ R n c, (actualCech_comm R n c).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨_, ⟨(cechEquiv₀ R n).symm z, rfl⟩, ?_⟩
    change cechEquiv₁ R n _ = _
    rw [actualCech_comm, AddEquiv.apply_symm_apply]

/-- **(T11, degree 1)** `H¹(actual standard Čech of O(n)) ≃+ P1Cech.H1 R R n`. -/
def actualH1Equiv (n : ℤ) : actualH1 R n ≃+ P1Cech.H1 R R n :=
  QuotientAddGroup.congr _ _ (cechEquiv₁ R n) (map_range_actual R n)

end ArithCoh.P1Geom
