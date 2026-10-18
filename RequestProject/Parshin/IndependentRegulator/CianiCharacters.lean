import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-! The rational character model for three two-dimensional nontrivial
Klein-four eigenspaces. This uses Mathlib's actual third exterior power.
Realizing this model in Ciani cohomology, projecting the Ceresa cycle and
constructing its regulator are separate geometric tasks. -/
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArithCoh.Parshin.IndependentRegulator.Ciani

abbrev G := Fin 2 × Fin 2
abbrev H := Fin 6 → ℚ
abbrev W := ⋀[ℚ]^3 H
abbrev Index := Set.powersetCard (Fin 6) 3

/-- Computable enumeration used by the finite character certificates. -/
local instance indexFintype : Fintype Index :=
  Fintype.ofFinset ((Finset.univ : Finset (Fin 6)).powersetCard 3)
    (by intro s; simp [Set.powersetCard])

def sign (a : Fin 2) : ℚ := if a = 0 then 1 else -1
def character (g : G) (block : ℕ) : ℚ :=
  if block = 0 then sign g.1 else if block = 1 then sign g.2 else sign g.1*sign g.2

theorem three_characters_product (g : G) :
    character g 0*character g 1*character g 2 = 1 := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [character, sign]

def action (g : G) : H →ₗ[ℚ] H where
  toFun x i := character g (i.val/2)*x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]

def wedgeWeight (g : G) (s : Index) : ℚ :=
  ∏ i ∈ s.val, character g (i.val/2)

theorem wedgeWeight_ordered (g : G) (s : Index) : wedgeWeight g s =
    ∏ i : Fin 3, character g ((Set.powersetCard.ofFinEmbEquiv.symm s i).val/2) := by
  unfold wedgeWeight
  rw [← Finset.map_orderEmbOfFin_univ s.val s.prop, Finset.prod_map]
  rfl

def good (s : Index) : Prop := ∀ g : G, wedgeWeight g s = 1
instance goodDecidable : DecidablePred good := fun s => inferInstanceAs
  (Decidable (∀ g : G, wedgeWeight g s = 1))

def oneFromEach (s : Index) : Prop :=
  ∀ b : Fin 3, (s.val.filter fun i => i.val/2 = b.val).card = 1
instance oneFromEachDecidable : DecidablePred oneFromEach := fun s => inferInstanceAs
  (Decidable (∀ b : Fin 3, (s.val.filter fun i => i.val/2 = b.val).card = 1))

/-- Among the twenty exterior basis monomials, precisely the eight with
one vector from each block have trivial character. Kernel finite certificate. -/
theorem invariant_index_classification : ∀ s : Index, good s ↔ oneFromEach s := by
  decide +kernel

theorem invariant_index_count : Fintype.card {s : Index // good s} = 8 := by decide +kernel

def hBasis : Module.Basis (Fin 6) ℚ H := Pi.basisFun ℚ (Fin 6)
def wedgeBasis : Module.Basis Index ℚ W := hBasis.exteriorPower 3

theorem action_basis (g : G) (i : Fin 6) :
    action g (hBasis i) = character g (i.val/2) • hBasis i := by
  ext j
  by_cases hij : i = j
  · subst j
    simp [action, hBasis, Pi.basisFun_apply]
  · simp [action, hBasis, Pi.basisFun_apply, hij, Ne.symm hij]

/-- The weights are those of the actual functorial exterior-power action,
not an unrelated table of signs. -/
theorem wedge_action_basis (g : G) (s : Index) :
    exteriorPower.map 3 (action g) (wedgeBasis s) = wedgeWeight g s • wedgeBasis s := by
  rw [wedgeBasis, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    wedgeWeight_ordered]
  unfold exteriorPower.ιMulti_family
  change exteriorPower.ιMulti ℚ 3
    (fun i => action g (hBasis (Set.powersetCard.ofFinEmbEquiv.symm s i))) = _
  simp_rw [action_basis]
  exact (exteriorPower.ιMulti ℚ 3).toMultilinearMap.map_smul_univ _ _

theorem wedge_action_coordinates (g : G) (x : W) (s : Index) :
    wedgeBasis.repr (exteriorPower.map 3 (action g) x) s =
      wedgeWeight g s * wedgeBasis.repr x s := by
  classical
  have hmap : (wedgeBasis.coord s).comp (exteriorPower.map 3 (action g)) =
      wedgeWeight g s • wedgeBasis.coord s := by
    apply wedgeBasis.ext
    intro i
    change wedgeBasis.coord s (exteriorPower.map 3 (action g) (wedgeBasis i)) =
      wedgeWeight g s • wedgeBasis.coord s (wedgeBasis i)
    rw [wedge_action_basis, map_smul]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, smul_eq_mul]
    by_cases hi : i = s <;> simp [hi]
  simpa only [LinearMap.comp_apply, Module.Basis.coord_apply,
    LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun hmap x

def fixedWedge : Submodule ℚ W :=
  ⨅ g : G, LinearMap.ker (exteriorPower.map 3 (action g) - LinearMap.id)

def coordinateSupport : Submodule ℚ (Index →₀ ℚ) :=
  Finsupp.supported ℚ ℚ {s | good s}

theorem fixedWedge_eq_supported : fixedWedge =
    coordinateSupport.comap wedgeBasis.repr.toLinearMap := by
  ext x
  simp only [fixedWedge, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Submodule.mem_comap]
  constructor
  · intro hx
    change ↑(wedgeBasis.repr x).support ⊆ {s | good s}
    intro s hs
    have hn := Finsupp.mem_support_iff.mp hs
    intro g
    have eqn := wedge_action_coordinates g x s
    rw [hx g] at eqn
    have := (mul_eq_mul_right_iff).mp
      (show wedgeWeight g s * wedgeBasis.repr x s = 1 * wedgeBasis.repr x s by
        simpa using eqn.symm)
    exact this.resolve_right hn
  · intro hx g
    apply wedgeBasis.repr.injective
    ext s
    rw [wedge_action_coordinates]
    by_cases hs : wedgeBasis.repr x s = 0
    · simp [hs]
    · have hgood : good s := hx (Finsupp.mem_support_iff.mpr hs)
      rw [hgood g, one_mul]

/-- Explicit coordinate equivalence for the invariant subspace. -/
def fixedWedgeEquiv : fixedWedge ≃ₗ[ℚ] ({s : Index // good s} →₀ ℚ) :=
  (LinearEquiv.ofEq _ _ fixedWedge_eq_supported).trans
    ((LinearEquiv.ofSubmodule' wedgeBasis.repr coordinateSupport).trans
      (Finsupp.supportedEquivFinsupp (R := ℚ) {s | good s}))

theorem fixedWedge_finrank : Module.finrank ℚ fixedWedge = 8 := by
  rw [fixedWedgeEquiv.finrank_eq]
  simp [invariant_index_count]

end ArithCoh.Parshin.IndependentRegulator.Ciani
