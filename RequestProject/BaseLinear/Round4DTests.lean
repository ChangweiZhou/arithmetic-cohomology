module

public import RequestProject.BaseLinear.P1RegressionModels

/-!
# Round 4D tests (XII)

1. `R = ℤ` reproduces the Round-4C finite free models (`ofFiniteFree`, `toFiniteFreeModelZ`,
   round trip `toFiniteFreeModelZ_ofFiniteFree`).
2. A finite projective rank-one module that need not be free is accepted as a term: the
   codifferent `d_K⁻¹` (`dinvModel`), with no basis chosen; B11 applies to it.
3. Torsion in `H¹` stays visible: for `δ = 2 : ℤ → ℤ` the model of B7 has
   `coker d ≃ ℤ/2`, a nonzero `2`-torsion class (`torsion_visible`).
4. Restriction `𝓞_K → ℤ` gives the same compact cone (`p1OKModel` vs the Round-4C `p1Model`).
5. `ℙ¹`, `O(0)`;  6. `ℙ¹`, `O(-2)`;  7. `ℙ¹`, `O(2)` / `O(-4)`.
8. B11 in all three degrees.
9. B12 for a nontrivial model change: the stabilisation `M ⊕ [R --id--> R]` (`stabilize`).
10. B13 against `p1_numberField_arithmetic_duality` (`p1NFDuality_h1/h2`).
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.P1Geom ArithCoh.P1Cech NumberField ArithCoh.NF

namespace ArithCoh

/-! ### Generic constructions used by the tests -/

section Generic

variable {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [AddCommGroup C1]
  [Module R C0] [Module R C1] {δ : C0 →ₗ[R] C1}

namespace FiniteProjectiveModel

/-- A complex of finite projective modules is its own model. -/
def self [Module.Projective R C0] [Module.Finite R C0] [Module.Projective R C1]
    [Module.Finite R C1] (δ : C0 →ₗ[R] C1) : FiniteProjectiveModel R δ where
  P0 := C0
  P1 := C1
  d := δ
  toC := TwoTermHom.id δ
  quasiIso := isQuasiIso_id δ

variable (M : FiniteProjectiveModel R δ)

/-- The projection `M ⊕ [R --id--> R] → M`. -/
def stabProj : TwoTermHom (M.d.prodMap (LinearMap.id : R →ₗ[R] R)) M.d where
  f0 := LinearMap.fst R M.P0 R
  f1 := LinearMap.fst R M.P1 R
  comm := by ext x <;> simp

/-- The inclusion `M → M ⊕ [R --id--> R]`. -/
def stabIncl : TwoTermHom M.d (M.d.prodMap (LinearMap.id : R →ₗ[R] R)) where
  f0 := LinearMap.inl R M.P0 R
  f1 := LinearMap.inl R M.P1 R
  comm := by ext x <;> simp

/-- `M ⊕ [R --id--> R] ≃ M` up to chain homotopy. -/
def stabEquiv : TwoTermHomotopyEquiv (M.d.prodMap (LinearMap.id : R →ₗ[R] R)) M.d where
  hom := stabProj M
  inv := stabIncl M
  homInvId :=
    { h := -(LinearMap.inr R M.P0 R ∘ₗ LinearMap.snd R M.P1 R)
      h0 := by ext x <;> simp [stabProj, stabIncl]
      h1 := by ext x <;> simp [stabProj, stabIncl] }
  invHomId :=
    { h := 0
      h0 := by ext x; simp [stabProj, stabIncl]
      h1 := by ext x; simp [stabProj, stabIncl] }

/-- **A nontrivial model change**: the stabilisation `M ⊕ [R --id--> R]` of a finite projective
model is again a finite projective model of the same complex (its terms are not those of `M`). -/
abbrev stabilize : FiniteProjectiveModel R δ where
  P0 := M.P0 × R
  P1 := M.P1 × R
  d := M.d.prodMap LinearMap.id
  toC := M.toC.comp (stabProj M)
  quasiIso := M.quasiIso.comp (stabEquiv M).isQuasiIso

end FiniteProjectiveModel

end Generic

/-! ### Test 1: `R = ℤ` reproduces the Round-4C finite free models -/

section IntCase

variable {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1] {δ : C0 →ₗ[ℤ] C1}

/-- Every Round-4C finite free model is a finite projective `ℤ`-model. -/
def FiniteFreeModel.ofFiniteFree (M : FiniteFreeModel δ) : FiniteProjectiveModel ℤ δ where
  P0 := M.P0
  P1 := M.P1
  d := M.d
  toC := M.toC
  quasiIso := M.quasiIso

/-- **Test 1.** Over `ℤ` the terms of every finite projective model are finite free: the
`R = ℤ` case of the new notion is exactly the Round-4C notion of a finite free model. -/
theorem FiniteProjectiveModel.free_of_int (M : FiniteProjectiveModel ℤ δ) :
    letI := M.mod0; letI := M.mod1; Module.Free ℤ M.P0 ∧ Module.Free ℤ M.P1 := by
  letI := M.mod0; letI := M.mod1
  haveI : Module.IsTorsionFree ℤ M.P0 := isTorsionFree_of_flat_dedekind
  haveI : Module.IsTorsionFree ℤ M.P1 := isTorsionFree_of_flat_dedekind
  exact ⟨Module.free_of_finite_type_torsion_free', Module.free_of_finite_type_torsion_free'⟩

/-- **Test 1.** The old model, viewed as a finite projective `ℤ`-model, has literally the same
differential, comparison map and compact cohomology. -/
example (M : FiniteFreeModel δ) :
    (FiniteFreeModel.ofFiniteFree M).d = M.d ∧
      H1cmp ((FiniteFreeModel.ofFiniteFree M).d.restrictScalars ℤ) = H1cmp (M.d.restrictScalars ℤ) :=
  ⟨rfl, rfl⟩

end IntCase

/-! ### Test 2: the (possibly nonfree) rank-one codifferent as a term -/

section Dinv

variable (K : Type) [Field K] [NumberField K]

/-- **Test 2.** The codifferent `d_K⁻¹` (finite projective of rank one over `𝓞_K`, free iff its
class in the class group is trivial) is accepted as a term of a finite projective model, without
choosing a basis: the complex `d_K⁻¹ --0--> d_K⁻¹`. -/
def dinvModel : FiniteProjectiveModel (𝓞 K) (0 : DinvK K →ₗ[𝓞 K] DinvK K) :=
  FiniteProjectiveModel.self _

/-- The codifferent is invertible (rank one). -/
example : Module.Invertible (𝓞 K) (DinvK K) := inferInstance

/-- **Test 2.** B11 for the codifferent model. -/
example : letI : TopologicalSpace (dinvModel K).P0 := ⊥; letI : TopologicalSpace (dinvModel K).P1 := ⊥
    Nonempty (ContChar (H1cmp ((dinvModel K).d.restrictScalars ℤ)) ≃+
      RevH1 (𝓞 K) (dinvModel K).d) := by
  letI : TopologicalSpace (dinvModel K).P0 := ⊥; letI : TopologicalSpace (dinvModel K).P1 := ⊥
  exact (FiniteProjectiveModel.geometricModel_codifferentDuality (dinvModel K)).2.1

end Dinv

/-! ### Test 3: torsion in `H¹` stays visible -/

section Torsion

/-- Multiplication by `2` on `ℤ`. -/
def twoMul : ℤ →ₗ[ℤ] ℤ := 2 • LinearMap.id

lemma twoMul_ker : LinearMap.ker twoMul = ⊥ := by
  ext x; simp [twoMul]

lemma one_not_mem_range_twoMul : (1 : ℤ) ∉ LinearMap.range twoMul := by
  rintro ⟨x, hx⟩
  simp [twoMul] at hx
  omega

/-- **Test 3 (B7 with torsion).** `δ = 2 : ℤ → ℤ` has `H⁰ = 0` and `H¹ = ℤ/2` (torsion, not
projective); B7 still produces a finite projective model. -/
theorem twoMul_model : Nonempty (FiniteProjectiveModel ℤ twoMul) := by
  have hk : Module.Finite ℤ (LinearMap.ker twoMul) := inferInstance
  have ht : Module.IsTorsionFree ℤ (LinearMap.ker twoMul) := inferInstance
  have hc : Module.Finite ℤ (ℤ ⧸ LinearMap.range twoMul) := inferInstance
  exact exists_finiteProjectiveModel hk ht hc

/-- **Test 3.** In every finite projective model of `δ = 2`, `H¹ = coker d` contains a nonzero
`2`-torsion class: torsion is not lost by passing to projective terms. -/
theorem torsion_visible (M : FiniteProjectiveModel ℤ twoMul) :
    letI := M.mod0; letI := M.mod1; ∃ x : TwoTermH1 M.d, x ≠ 0 ∧ x + x = 0 := by
  letI := M.mod0; letI := M.mod1
  refine ⟨M.H1_equiv.symm (Submodule.Quotient.mk 1), ?_, ?_⟩
  · intro h
    have : (Submodule.Quotient.mk 1 : ℤ ⧸ LinearMap.range twoMul) = 0 := by
      simpa using congrArg M.H1_equiv h
    exact one_not_mem_range_twoMul ((Submodule.Quotient.mk_eq_zero _).1 this)
  · rw [← map_add, ← Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2 ⟨1, ?_⟩),
      map_zero]
    simp [twoMul]

end Torsion

end ArithCoh

namespace ArithCoh.Curves

section P1

variable (K : Type) [Field K] [NumberField K]

/-! ### Test 4: restriction `𝓞_K → ℤ` gives the same compact cone -/

/-- **Test 4.** The compact cohomology of the Round-4C model underlying the `𝓞_K`-model of `O(n)`
is literally the compact cohomology of the `𝓞_K`-model (no change under `𝓞_K → ℤ`) ... -/
example (n : ℤ) :
    H1arGeom (p1OKModel K n).toGeomModel = H1cmp ((p1OKModel K n).d.restrictScalars ℤ) := rfl

/-- ... and the canonical Round-4C comparison identifies it with the compact cohomology of the
Round-4C model, e.g. `p1Model` (B10). -/
example (n : ℤ) (M' : GeomModel (P1Twist (𝓞 K) n) (p1Cover (𝓞 K))) :=
  okModel_compactCone_equiv (p1OKModel K n) M'

/-- In particular for the Round-4C `ℙ¹` model `p1Model`. -/
example (n : ℤ) : (p1OKModel K n).toGeomModel.P0 = (p1Model (𝓞 K) n).P0 := rfl

/-! ### Tests 5–7: `O(0)`, `O(-2)`, `O(2)/O(-4)` -/

/-- **Test 5.** `O(0)`: the model is `𝓞_K --0--> 0`. -/
example : (p1OKModel K 0).P0 = (Fin 1 → 𝓞 K) ∧ (p1OKModel K 0).P1 = (Fin 0 → 𝓞 K) := ⟨rfl, rfl⟩

/-- **Test 6.** `O(-2)`: the model is `0 --0--> 𝓞_K` (`H¹ ≃ 𝓞_K`). -/
example : (p1OKModel K (-2)).P0 = (Fin 0 → 𝓞 K) ∧ (p1OKModel K (-2)).P1 = (Fin 1 → 𝓞 K) :=
  ⟨rfl, rfl⟩

/-- **Test 7.** `O(2)`: `𝓞_K³ --0--> 0`;  `O(-4)`: `0 --0--> 𝓞_K³`. -/
example : (p1OKModel K 2).P0 = (Fin 3 → 𝓞 K) ∧ (p1OKModel K (-4)).P1 = (Fin 3 → 𝓞 K) :=
  ⟨rfl, rfl⟩

section Topology

variable [TopologicalSpace (𝓞 K)]

/-- **Tests 5, 10.** B13 for `O(0)`. -/
example (χ : ContChar (H1ar (𝓞 K) 0)) :
    p1NFDuality_h1 K 0 χ = p1DualIdent1 K 0 (FiniteProjectiveModel.codiffDuality_h1 (p1OKModel K 0) χ) :=
  p1_regression_h1 K 0 χ

/-- **Tests 6, 10.** B13 for `O(-2)`, degrees 1 and 2. -/
example (χ : ContChar (H1ar (𝓞 K) (-2))) :
    p1NFDuality_h1 K (-2) χ =
      p1DualIdent1 K (-2) (FiniteProjectiveModel.codiffDuality_h1 (p1OKModel K (-2)) χ) :=
  p1_regression_h1 K (-2) χ

example (χ : ContChar (H2ar (𝓞 K) (-2))) :
    p1NFDuality_h2 K (-2) χ =
      p1DualIdent0 K (-2) (FiniteProjectiveModel.codiffDuality_h2 (p1OKModel K (-2)) χ) :=
  p1_regression_h2 K (-2) χ

/-- **Tests 7, 10.** B13 for the dual pair `O(2)` / `O(-4)` (`-n-2`). -/
example (χ : ContChar (H1ar (𝓞 K) 2)) :
    p1NFDuality_h1 K 2 χ = p1DualIdent1 K 2 (FiniteProjectiveModel.codiffDuality_h1 (p1OKModel K 2) χ) :=
  p1_regression_h1 K 2 χ

example (χ : ContChar (H2ar (𝓞 K) (-4))) :
    p1NFDuality_h2 K (-4) χ =
      p1DualIdent0 K (-4) (FiniteProjectiveModel.codiffDuality_h2 (p1OKModel K (-4)) χ) :=
  p1_regression_h2 K (-4) χ

/-! ### Test 8: B11 in all three degrees -/

/-- **Test 8.** B11 in degrees 0, 1, 2 for the `ℙ¹` model of `O(n)` (all `n`; e.g. `n = -2`). -/
example (n : ℤ) :
    Nonempty (ContChar (H0cmp ((p1OKModel K n).d.restrictScalars ℤ)) ≃+ RevH2) ∧
    Nonempty (ContChar (H1cmp ((p1OKModel K n).d.restrictScalars ℤ)) ≃+
      RevH1 (𝓞 K) (p1OKModel K n).d) ∧
    Nonempty (ContChar (H2cmp ((p1OKModel K n).d.restrictScalars ℤ)) ≃+
      RevH0 (𝓞 K) (p1OKModel K n).d) :=
  FiniteProjectiveModel.geometricModel_codifferentDuality (p1OKModel K n)

example : FiniteProjectiveModel.CodiffDualityStatement (p1OKModel K (-2)) :=
  FiniteProjectiveModel.codiffDualityStatement_holds _

/-- **Test 8.** B11 (all three degrees) for any `𝓞_K`-model of a line bundle on any scheme over
`Spec 𝓞_K`, with discrete topologies. -/
example {X : Scheme.{0}} (φ : 𝓞 K →+* Γ(X, ⊤)) {L : X.Modules} {𝔘 : FiniteAffineCover X}
    (M : OKGeomModel φ L 𝔘) : FiniteProjectiveModel.CodiffDualityStatement M :=
  FiniteProjectiveModel.codiffDualityStatement_holds M

/-! ### Tests 9, 10: B12 for a nontrivial model change, B13 for an arbitrary model -/

/-- **Test 9.** B12 for the nontrivial model change `P_n ↝ P_n ⊕ [𝓞_K --id--> 𝓞_K]`. -/
example (n : ℤ) :
    FiniteProjectiveModel.CodiffIndependenceStatement (p1OKModel K n) (p1OKModel K n).stabilize :=
  FiniteProjectiveModel.codiffIndependenceStatement_holds _ _

example : FiniteProjectiveModel.CodiffIndependenceStatement (p1OKModel K (-2))
    (p1OKModel K (-2)).stabilize :=
  FiniteProjectiveModel.codiffIndependenceStatement_holds _ _

variable [DiscreteTopology (𝓞 K)]

/-- **Test 10.** B13 for the stabilised (nontrivially changed) model of `O(n)`. -/
example (n : ℤ) (χ : ContChar (H1cmp ((p1OKModel K n).stabilize.d.restrictScalars ℤ))) :
    p1NFDuality_h1 K n (p1CmpDual1 K n (p1OKModel K n).stabilize χ) =
      p1DualIdent1 K n (FiniteProjectiveModel.revCmpEquiv1 (p1OKModel K n)
        (p1OKModel K n).stabilize
        (FiniteProjectiveModel.codiffDuality_h1 (p1OKModel K n).stabilize χ)) :=
  p1_regression_anyModel_h1 K n _ χ

end Topology

end P1

end ArithCoh.Curves
