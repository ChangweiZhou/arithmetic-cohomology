import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! The bielliptic rational representation, using actual exterior and tensor
powers. Its realization in curve cohomology, the Lefschetz identification,
Ceresa projection and comparison under the isogeny are geometric obligations.
No cycle-height estimate follows from these dimension calculations. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
open scoped BigOperators TensorProduct
namespace ArithCoh.Parshin.IndependentRegulator.Bielliptic

abbrev H := Fin 6 → ℚ
abbrev V := Fin 2 → ℚ
abbrev P := Fin 4 → ℚ
abbrev W := ⋀[ℚ]^3 H
abbrev WP := ⋀[ℚ]^2 P
abbrev Index := Set.powersetCard (Fin 6) 3
abbrev PairIndex := Set.powersetCard (Fin 4) 2

local instance indexFintype : Fintype Index :=
  Fintype.ofFinset ((Finset.univ : Finset (Fin 6)).powersetCard 3)
    (by intro s; simp [Set.powersetCard])
local instance pairFintype : Fintype PairIndex :=
  Fintype.ofFinset ((Finset.univ : Finset (Fin 4)).powersetCard 2)
    (by intro s; simp [Set.powersetCard])

def sign (i : Fin 6) : ℚ := if i.val < 2 then 1 else -1
def involution : H →ₗ[ℚ] H where
  toFun x i := sign i*x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]

theorem involution_squared : involution.comp involution = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  change sign i*(sign i*x i) = x i
  fin_cases i <;> simp [sign]

def weight (s : Index) : ℚ := ∏ i ∈ s.val, sign i
def good (s : Index) : Prop := weight s = 1
instance goodDecidable : DecidablePred good := fun s => inferInstanceAs (Decidable (weight s=1))

theorem invariant_index_classification : ∀ s : Index,
    good s ↔ (s.val.filter fun i => i.val < 2).card = 1 := by decide +kernel
theorem invariant_index_count : Fintype.card {s : Index // good s} = 12 := by decide +kernel

def hBasis : Module.Basis (Fin 6) ℚ H := Pi.basisFun ℚ (Fin 6)
def wedgeBasis : Module.Basis Index ℚ W := hBasis.exteriorPower 3

theorem involution_basis (i : Fin 6) : involution (hBasis i) = sign i • hBasis i := by
  ext j
  by_cases hij : i=j
  · subst j; simp [involution, hBasis, Pi.basisFun_apply]
  · simp [involution, hBasis, Pi.basisFun_apply, hij, Ne.symm hij]

theorem weight_ordered (s : Index) : weight s =
    ∏ i : Fin 3, sign (Set.powersetCard.ofFinEmbEquiv.symm s i) := by
  unfold weight
  rw [← Finset.map_orderEmbOfFin_univ s.val s.prop, Finset.prod_map]
  rfl

theorem wedge_action_basis (s : Index) :
    exteriorPower.map 3 involution (wedgeBasis s) = weight s • wedgeBasis s := by
  rw [wedgeBasis, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, weight_ordered]
  unfold exteriorPower.ιMulti_family
  change exteriorPower.ιMulti ℚ 3
    (fun i => involution (hBasis (Set.powersetCard.ofFinEmbEquiv.symm s i))) = _
  simp_rw [involution_basis]
  exact (exteriorPower.ιMulti ℚ 3).toMultilinearMap.map_smul_univ _ _

theorem wedge_action_coordinates (x : W) (s : Index) :
    wedgeBasis.repr (exteriorPower.map 3 involution x) s = weight s*wedgeBasis.repr x s := by
  classical
  have hm : (wedgeBasis.coord s).comp (exteriorPower.map 3 involution) =
      weight s • wedgeBasis.coord s := by
    apply wedgeBasis.ext
    intro j
    change wedgeBasis.coord s (exteriorPower.map 3 involution (wedgeBasis j)) =
      weight s • wedgeBasis.coord s (wedgeBasis j)
    rw [wedge_action_basis, map_smul]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, smul_eq_mul]
    by_cases hj : j=s <;> simp [hj]
  simpa only [LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.smul_apply,
    smul_eq_mul] using LinearMap.congr_fun hm x

def fixedWedge : Submodule ℚ W := LinearMap.ker (exteriorPower.map 3 involution-LinearMap.id)
def coordinateSupport : Submodule ℚ (Index →₀ ℚ) := Finsupp.supported ℚ ℚ {s | good s}

theorem fixedWedge_eq_supported : fixedWedge = coordinateSupport.comap wedgeBasis.repr.toLinearMap := by
  ext x
  simp only [fixedWedge, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, Submodule.mem_comap]
  constructor
  · intro hx
    change ↑(wedgeBasis.repr x).support ⊆ {s | good s}
    intro s hs
    have hn := Finsupp.mem_support_iff.mp hs
    have eqn := wedge_action_coordinates x s
    rw [hx] at eqn
    exact ((mul_eq_mul_right_iff).mp (show weight s*wedgeBasis.repr x s =
      1*wedgeBasis.repr x s by simpa using eqn.symm)).resolve_right hn
  · intro hx
    apply wedgeBasis.repr.injective
    ext s
    rw [wedge_action_coordinates]
    by_cases hs : wedgeBasis.repr x s=0
    · simp [hs]
    · have hg : good s := hx (Finsupp.mem_support_iff.mpr hs)
      rw [hg, one_mul]

def fixedWedgeEquiv : fixedWedge ≃ₗ[ℚ] ({s : Index // good s} →₀ ℚ) :=
  (LinearEquiv.ofEq _ _ fixedWedge_eq_supported).trans
    ((LinearEquiv.ofSubmodule' wedgeBasis.repr coordinateSupport).trans
      (Finsupp.supportedEquivFinsupp (R:=ℚ) {s | good s}))

theorem invariant_exterior_finrank : Module.finrank ℚ fixedWedge=12 := by
  rw [fixedWedgeEquiv.finrank_eq]
  simp [invariant_index_count]

def crossSet (i : Fin 2 × PairIndex) : Finset (Fin 6) :=
  insert ⟨i.1.val, by omega⟩ (i.2.val.map
    ⟨fun j => ⟨j.val+2, by omega⟩, by intro a b h; apply Fin.ext; simpa using congrArg Fin.val h⟩)

theorem crossSet_card : ∀ i : Fin 2 × PairIndex, (crossSet i).card=3 := by decide +kernel
def crossIndex (i : Fin 2 × PairIndex) : {s : Index // good s} :=
  ⟨⟨crossSet i, crossSet_card i⟩, by
    apply (invariant_index_classification _).2
    exact (by decide +kernel : ∀ i : Fin 2 × PairIndex,
      ((crossSet i).filter fun j => j.val<2).card=1) i⟩
theorem crossIndex_bijective : Function.Bijective crossIndex := by decide +kernel
def crossEquiv : (Fin 2 × PairIndex) ≃ {s : Index // good s} :=
  Equiv.ofBijective crossIndex crossIndex_bijective
def pBasis : Module.Basis PairIndex ℚ WP := (Pi.basisFun ℚ (Fin 4)).exteriorPower 2
def invariantTensorBasis : Module.Basis (Fin 2 × PairIndex) ℚ (V ⊗[ℚ] WP) :=
  (Pi.basisFun ℚ (Fin 2)).tensorProduct pBasis

/-- Actual invariant exterior power is identified with V tensor wedge² P. -/
def invariantTensorEquiv : fixedWedge ≃ₗ[ℚ] (V ⊗[ℚ] WP) :=
  fixedWedgeEquiv.trans ((Finsupp.domLCongr crossEquiv.symm).trans invariantTensorBasis.repr.symm)

def pairSet (i : Fin 6) : Finset (Fin 4) := ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}] i
theorem pairSet_card : ∀ i, (pairSet i).card=2 := by decide +kernel
def pairIndex (i : Fin 6) : PairIndex := ⟨pairSet i, pairSet_card i⟩
theorem pairIndex_bijective : Function.Bijective pairIndex := by decide +kernel
def pairEquiv : Fin 6 ≃ PairIndex := Equiv.ofBijective pairIndex pairIndex_bijective
def pairCoordinates : WP ≃ₗ[ℚ] (Fin 6 → ℚ) :=
  (pBasis.reindex pairEquiv.symm).repr.trans (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin 6))

def contraction : (Fin 6 → ℚ) →ₗ[ℚ] ℚ where
  toFun x := x 0+x 5
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring
def theta : Fin 6 → ℚ := ![1,0,0,0,0,1]
def primitiveCoordinates : Submodule ℚ (Fin 6 → ℚ) := LinearMap.ker contraction
def projector : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) :=
  LinearMap.id - (1/2 : ℚ) • (LinearMap.smulRight contraction theta)

theorem contraction_theta : contraction theta=2 := by decide +kernel
theorem projector_formula (x : Fin 6 → ℚ) : projector x=x-(contraction x/2) • theta := by
  ext i; simp [projector]; ring
theorem projector_contraction (x : Fin 6 → ℚ) : contraction (projector x)=0 := by
  rw [projector_formula, map_sub, map_smul, contraction_theta]
  simp
theorem projector_fixes_primitive (x : Fin 6 → ℚ) (hx : x ∈ primitiveCoordinates) :
    projector x=x := by
  have hc : contraction x=0 := hx
  rw [projector_formula, hc]; simp
theorem projector_idempotent : projector.comp projector=projector := by
  apply LinearMap.ext
  intro x
  funext i
  have h := projector_fixes_primitive (projector x) (projector_contraction x)
  exact congrFun h i
theorem projector_range : LinearMap.range projector=primitiveCoordinates := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact projector_contraction y
  · intro hx; exact ⟨x,projector_fixes_primitive x hx⟩

/-- Five independent coordinates with sixth coordinate minus the first. -/
def primitiveEquiv : primitiveCoordinates ≃ₗ[ℚ] (Fin 5 → ℚ) where
  toFun x := ![x.val 0,x.val 1,x.val 2,x.val 3,x.val 4]
  invFun y := ⟨![y 0,y 1,y 2,y 3,y 4,-y 0], by simp [primitiveCoordinates, contraction]⟩
  left_inv x := by
    apply Subtype.ext
    have hc : x.val 0+x.val 5=0 := x.prop
    ext i
    fin_cases i <;> simp <;> linarith
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

theorem primitive_finrank : Module.finrank ℚ primitiveCoordinates=5 := by
  rw [primitiveEquiv.finrank_eq]
  simp
theorem projector_rank_five : Module.finrank ℚ (LinearMap.range projector)=5 := by
  rw [projector_range]; exact primitive_finrank

def primitiveP : Submodule ℚ WP := primitiveCoordinates.comap pairCoordinates.toLinearMap
def primitivePEquiv : primitiveP ≃ₗ[ℚ] (Fin 5 → ℚ) :=
  (LinearEquiv.ofSubmodule' pairCoordinates primitiveCoordinates).trans primitiveEquiv
def primitivePBasis : Module.Basis (Fin 5) ℚ primitiveP :=
  (Pi.basisFun ℚ (Fin 5)).map primitivePEquiv.symm
def primitiveTensorBasis : Module.Basis (Fin 2 × Fin 5) ℚ (V ⊗[ℚ] primitiveP) :=
  (Pi.basisFun ℚ (Fin 2)).tensorProduct primitivePBasis

/-- The bielliptic primitive invariant target has rank ten, not eight. -/
theorem primitive_tensor_finrank : Module.finrank ℚ (V ⊗[ℚ] primitiveP)=10 := by
  rw [Module.finrank_eq_card_basis primitiveTensorBasis]
  norm_num [Fintype.card_prod]

def thetaP : WP := pairCoordinates.symm theta
def actualContraction : WP →ₗ[ℚ] ℚ := contraction.comp pairCoordinates.toLinearMap
def actualProjector : WP →ₗ[ℚ] WP :=
  pairCoordinates.symm.toLinearMap.comp (projector.comp pairCoordinates.toLinearMap)

theorem actual_contraction_theta : actualContraction thetaP=2 := by
  simp [actualContraction, thetaP, contraction_theta]
theorem actual_projector_formula (x : WP) :
    actualProjector x=x-(actualContraction x/2) • thetaP := by
  apply pairCoordinates.injective
  simp [actualProjector, actualContraction, thetaP, projector_formula]
theorem actual_projector_idempotent : actualProjector.comp actualProjector=actualProjector := by
  apply LinearMap.ext
  intro x
  apply pairCoordinates.injective
  have h := projector_fixes_primitive (projector (pairCoordinates x)) (projector_contraction _)
  simpa [actualProjector] using h

/-- The splitting explicitly removes theta/2 times contraction. This is a
linear-algebra splitting, not an identification of the two Ceresa cycles. -/
def coordinateSplit : (Fin 6 → ℚ) ≃ₗ[ℚ] (primitiveCoordinates × ℚ) where
  toFun x := (⟨projector x,projector_contraction x⟩,contraction x/2)
  invFun y := y.1.val+y.2 • theta
  left_inv x := by
    change projector x+(contraction x/2) • theta=x
    rw [projector_formula]
    module
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      have hc : contraction y.1.val=0 := y.1.prop
      change projector (y.1.val+y.2 • theta)=y.1.val
      rw [projector_formula, map_add, map_smul, hc, contraction_theta]
      simp
    · have hc : contraction y.1.val=0 := y.1.prop
      simp [hc, contraction_theta]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext; exact map_add projector x y
    · simp [map_add, add_div]
  map_smul' r x := by
    apply Prod.ext
    · apply Subtype.ext; exact map_smul projector r x
    · simp [map_smul, smul_eq_mul, mul_div_assoc]

def actualPrimitiveSplit : WP ≃ₗ[ℚ] (primitiveP × ℚ) :=
  pairCoordinates.trans (coordinateSplit.trans
    (LinearEquiv.prodCongr
      (LinearEquiv.ofSubmodule' pairCoordinates primitiveCoordinates).symm
      (LinearEquiv.refl ℚ ℚ)))

theorem actual_primitive_finrank : Module.finrank ℚ primitiveP=5 := by
  rw [primitivePEquiv.finrank_eq]; simp

/-- Full invariant space splits into its ten-dimensional primitive part and
the two-dimensional V tensor theta summand. Geometry must identify this
summand with the actual Lefschetz image on the curve Jacobian. -/
def invariantPrimitiveSplit : fixedWedge ≃ₗ[ℚ]
    ((V ⊗[ℚ] primitiveP) × (V ⊗[ℚ] ℚ)) :=
  invariantTensorEquiv.trans
    ((TensorProduct.congr (LinearEquiv.refl ℚ V) actualPrimitiveSplit).trans
      (TensorProduct.prodRight ℚ ℚ V primitiveP ℚ))

theorem lefschetz_tensor_finrank : Module.finrank ℚ (V ⊗[ℚ] ℚ)=2 := by
  simp [V,Module.finrank_tensorProduct]

def invariantPrimitiveProjection : fixedWedge →ₗ[ℚ] (V ⊗[ℚ] primitiveP) :=
  (LinearMap.fst ℚ (V ⊗[ℚ] primitiveP) (V ⊗[ℚ] ℚ)).comp invariantPrimitiveSplit.toLinearMap
def invariantLefschetz : Submodule ℚ fixedWedge := LinearMap.ker invariantPrimitiveProjection

local instance fixedAddGroup : AddCommGroup (↥fixedWedge) :=
  Submodule.addCommGroup (R:=ℚ) (M:=W) fixedWedge
local instance fixedFree : Module.Free ℚ (↥fixedWedge) :=
  Module.Free.of_equiv fixedWedgeEquiv.symm

theorem primitive_projection_surjective : Function.Surjective invariantPrimitiveProjection := by
  intro x
  refine ⟨invariantPrimitiveSplit.symm (x,0),?_⟩
  simp [invariantPrimitiveProjection]

def primitiveQuotientEquiv : (fixedWedge ⧸ invariantLefschetz) ≃ₗ[ℚ] (V ⊗[ℚ] primitiveP) :=
  LinearMap.quotKerEquivOfSurjective invariantPrimitiveProjection primitive_projection_surjective

theorem primitive_invariant_quotient_finrank :
    Module.finrank ℚ ((↥fixedWedge) ⧸ invariantLefschetz)=10 := by
  rw [primitiveQuotientEquiv.finrank_eq]
  exact primitive_tensor_finrank

theorem invariant_lefschetz_finrank : Module.finrank ℚ invariantLefschetz=2 := by
  letI : Module.Finite ℚ (↥fixedWedge) := Module.finite_of_finrank_pos
    (by rw [invariant_exterior_finrank]; norm_num)
  have h := Submodule.finrank_quotient_add_finrank (R:=ℚ) (M:=↥fixedWedge) invariantLefschetz
  rw [primitive_invariant_quotient_finrank,invariant_exterior_finrank] at h
  omega

end ArithCoh.Parshin.IndependentRegulator.Bielliptic
