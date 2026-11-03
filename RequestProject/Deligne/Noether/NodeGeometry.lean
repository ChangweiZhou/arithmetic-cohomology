import RequestProject.Faltings.Calculus.ArithmeticSurface
import RequestProject.Faltings.Calculus.WeightedFibreHodge
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Faltings 1984, §6 (N13, node part): the one-node fibre, `Y² = Z² = −1`, `Y·Z = 1`

Local computation at a node `p` of a regular model, branches `Y = V(x)`, `Z = V(y)` with
`𝔪_p = (x, y)` and `π = x·y` (thickness one, i.e. `Ô_p ≅ Λ[[x,y]]/(xy − π)`):
* `node_localIntersection_eq_one`: `(Y·Z)_p = ℓ(O_p/(x,y)) = 1`;
* `node_fibreMultiplicity`: `ord_Y π = ord_Z π = 1`, so `div π = Y + Z`.
Global, on the consumer's `IntersectionPairing` (RequestProject/Faltings/Calculus/ArithmeticSurface):
* `node_selfIntersection`, `node_geometry_of_local`: `Y² = Z² = −1`, `Y·Z = 1`.
Matrix form (RequestProject/Faltings/IntersectionMatrix*, WeightedFibreHodge):
* `nodeMatrix_unique`: the component matrix is `!![-1,1;1,-1]`;
* `nodeMatrix_radical`: Theorem 4(a) applies to it, radical = line of `F = Y + Z`.
The premises `Y·F = Z·F = 0` (a fibre is numerically trivial on vertical components) and
"`Y·Z` = sum of local lengths over `Y ∩ Z = {p}`" are properties of an intersection theory on an
actual regular arithmetic surface, which the tree does not construct (see the doc, N13).
-/

set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Deligne.Noether

/-! ### Local computation at the node -/

/-- **Local intersection number of the two branches at a node.** If the branches `Y = V(x)`,
`Z = V(y)` through a point of a regular surface generate its maximal ideal (`𝔪 = (x, y)`, i.e.
the complete local ring is `Λ[[x,y]]/(xy − π)`), then `(Y·Z)_p = ℓ(O/(x,y)) = 1`. -/
theorem node_localIntersection_eq_one {R : Type*} [CommRing R] (x y : R)
    (hm : (Ideal.span {x, y} : Ideal R).IsMaximal) :
    Module.length R (R ⧸ (Ideal.span {x, y} : Ideal R)) = 1 := by
  have : IsSimpleModule R (R ⧸ (Ideal.span {x, y} : Ideal R)) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨_, hm, ⟨LinearEquiv.refl R _⟩⟩
  exact Module.length_eq_one R _

/-- **Fibre multiplicities at a node of thickness one.** `π = x·y` in the local ring; `x` is a
local equation of `Y` and `y` is a unit along `Y` (and symmetrically). For the discrete
valuations `ordY`, `ordZ` of the two components, `ord_Y(π) = ord_Z(π) = 1`: the special fibre
is `div(π) = 1·Y + 1·Z`. -/
theorem node_fibreMultiplicity {R : Type*} [CommRing R] (x y : R)
    (ordY ordZ : AddValuation R (WithTop ℤ))
    (hxY : ordY x = 1) (hyY : ordY y = 0) (hxZ : ordZ x = 0) (hyZ : ordZ y = 1) :
    ordY (x * y) = 1 ∧ ordZ (x * y) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [AddValuation.map_mul, hxY, hyY, add_zero]
  · rw [AddValuation.map_mul, hxZ, hyZ, zero_add]

/-! ### Global: Y² = Z² = −1, Y·Z = 1 -/

open ArithCoh.Faltings.Calculus

variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]

/-- **N13 (node geometry), on the consumer's `IntersectionPairing`.** Let the special fibre be
`F = Y + Z` (multiplicities one, `node_fibreMultiplicity`), with `(Y·F) = (Z·F) = 0` and
`Y·Z = 1`. Then `Y² = Z² = −1`. -/
theorem node_selfIntersection (ip : IntersectionPairing Div) (Y Z : Div)
    (hYF : ip.pair Y (Y + Z) = 0) (hZF : ip.pair Z (Y + Z) = 0) (hYZ : ip.pair Y Z = 1) :
    ip.pair Y Y = -1 ∧ ip.pair Z Z = -1 := by
  rw [ip.add_right] at hYF hZF
  have hZY : ip.pair Z Y = 1 := by rw [ip.symm]; exact hYZ
  constructor <;> linarith

/-- **N13 from the local computation.** `Y·Z` is the sum of local lengths over `Y ∩ Z`; at a single
node with `𝔪 = (x, y)` this is `1`, hence `Y² = Z² = −1`, `Y·Z = 1`. -/
theorem node_geometry_of_local (ip : IntersectionPairing Div) (Y Z : Div)
    {R : Type*} [CommRing R] (x y : R) (hm : (Ideal.span {x, y} : Ideal R).IsMaximal)
    (hYF : ip.pair Y (Y + Z) = 0) (hZF : ip.pair Z (Y + Z) = 0)
    (hYZloc : ip.pair Y Z = ((Module.length R (R ⧸ (Ideal.span {x, y} : Ideal R))).toNat : ℝ)) :
    ip.pair Y Y = -1 ∧ ip.pair Z Z = -1 ∧ ip.pair Y Z = 1 := by
  have h1 : ip.pair Y Z = 1 := by
    rw [hYZloc, node_localIntersection_eq_one x y hm]; simp
  exact ⟨(node_selfIntersection ip Y Z hYF hZF h1).1, (node_selfIntersection ip Y Z hYF hZF h1).2, h1⟩

/-! ### The component matrix of a one-node fibre -/

open ArithCoh.Faltings.Arithmetic

/-- The intersection matrix of `Y, Z`: `!![-1, 1; 1, -1]`. -/
def nodeMatrix : Fin 2 → Fin 2 → ℝ := ![![-1, 1], ![1, -1]]

/-- **N13 (matrix form).** A symmetric `2×2` component matrix with fibre multiplicities `(1,1)`
(`Σ_j M i j = 0`) and `M 0 1 = 1` is `nodeMatrix`. -/
theorem nodeMatrix_unique (M : Fin 2 → Fin 2 → ℝ) (hSym : ∀ i j, M i j = M j i)
    (hFibre : ∀ i, ∑ j : Fin 2, M i j * 1 = 0) (h01 : M 0 1 = 1) : M = nodeMatrix := by
  have h0 := hFibre 0
  have h1 := hFibre 1
  simp only [Fin.sum_univ_two, mul_one] at h0 h1
  have h10 : M 1 0 = 1 := by rw [hSym]; exact h01
  funext i j
  fin_cases i <;> fin_cases j <;> simp [nodeMatrix] <;> linarith

theorem nodeMatrix_reachable (i j : Fin 2) : MatrixReachable nodeMatrix i j := by
  have e : MatrixReachable nodeMatrix 0 1 := MatrixReachable.edge (by simp [nodeMatrix])
  fin_cases i <;> fin_cases j
  · exact MatrixReachable.refl _
  · exact e
  · exact MatrixReachable.symm e
  · exact MatrixReachable.refl _

/-- **The one-node fibre satisfies Faltings' Theorem 4(a) hypotheses**, and so (by the existing
`fibreIntersection_zero_iff_multiple_of_full_fibre`) the radical of `nodeMatrix` is the line of
`F = Y + Z`. -/
theorem nodeMatrix_radical (u : Fin 2 → ℝ) :
    componentIntersection nodeMatrix u u = 0 ↔ ∃ c : ℝ, ∀ i, u i = c * 1 :=
  fibreIntersection_zero_iff_multiple_of_full_fibre nodeMatrix (fun _ => 1) u
    (fun _ => one_pos)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
    (by intro i; simp [Fin.sum_univ_two, nodeMatrix]; fin_cases i <;> simp)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [nodeMatrix])
    nodeMatrix_reachable 0

end ArithCoh.Deligne.Noether
