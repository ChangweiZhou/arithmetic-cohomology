import FaltingsChiInsertion.RequestProject_FiniteHermitian_HarmonicDecomposition

/-! Canonical auxiliary L2 structure for the
ordinary compatible-extension product. The underlying additive group,
complex module, and literal d.coprod e are unchanged. This scope is opt-in:
it does not install a global product norm and never defines a Faltings lambda
norm or assumes an isometry for an original geometric map. -/
noncomputable section
set_option autoImplicit false

namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleProductL2

variable {V Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- Pull back the checked WithLp 2 product inner product along its canonical
linear equivalence. Only the auxiliary cochain norm is selected here. -/
private def productCore : InnerProductSpace.Core ℂ (V × Q) := by
  let j := (WithLp.linearEquiv 2 ℂ (V × Q)).symm
  exact {
    inner := fun x y => inner ℂ (j x) (j y)
    conj_inner_symm := fun x y => inner_conj_symm _ _
    re_inner_nonneg := fun x => inner_self_nonneg
    add_left := fun x y z => by rw [map_add, inner_add_left]
    smul_left := fun x y z => by rw [map_smul, inner_smul_left]
    definite := fun x hx =>
      j.injective ((inner_self_eq_zero.mp hx).trans (map_zero j).symm) }

/-- Enabled only by the dedicated compatible-product scope. -/
scoped instance (priority := 1100) productNormedAddCommGroup :
    NormedAddCommGroup (V × Q) := by
  letI : InnerProductSpace.Core ℂ (V × Q) := productCore
  exact InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V × Q)

attribute [local instance] productNormedAddCommGroup

/-- Bind the direct seminormed receiver to the SAME Core-derived normed
structure; do not fall back to the ordinary product's supremum norm. -/
scoped instance (priority := 1100) productSeminormedAddCommGroup :
    SeminormedAddCommGroup (V × Q) :=
  (productNormedAddCommGroup (V := V) (Q := Q)).toSeminormedAddCommGroup

attribute [local instance] productSeminormedAddCommGroup

/-- The norm and inner product come from the SAME canonical pullback Core. -/
scoped instance (priority := 1100) productInnerProductSpace :
    InnerProductSpace ℂ (V × Q) := by
  letI : InnerProductSpace.Core ℂ (V × Q) := productCore
  exact InnerProductSpace.ofCore (𝕜 := ℂ) (F := V × Q)
    (inferInstance : PreInnerProductSpace.Core ℂ (V × Q))

attribute [local instance] productInnerProductSpace

/-- The canonical direct-sum inner product, not a lambda-line metric. -/
theorem product_inner_apply (x y : V × Q) :
    inner ℂ x y = inner ℂ x.1 y.1 + inner ℂ x.2 y.2 := rfl

-- Definitional interface audits: the ordinary product algebra is retained.
example (x y : V × Q) : x + y = (x.1 + y.1, x.2 + y.2) := rfl
example (a : ℂ) (x : V × Q) : a • x = (a • x.1, a • x.2) := rfl

section DifferentialAudit
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ Q] [FiniteDimensional ℂ W]
  (d : V →ₗ[ℂ] W) (e : Q →ₗ[ℂ] W)

example (v : V) (q : Q) : (d.coprod e) (v, q) = d v + e q := rfl
example : ArithCoh.FiniteHermitian.H0 (d.coprod e) = LinearMap.ker (d.coprod e) := rfl
example : ArithCoh.FiniteHermitian.B (d.coprod e) = LinearMap.range (d.coprod e) := rfl
end DifferentialAudit

#print axioms product_inner_apply
end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleProductL2
