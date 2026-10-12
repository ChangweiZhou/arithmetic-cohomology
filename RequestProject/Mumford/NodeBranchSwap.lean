module

public import RequestProject.Mumford.NodeChartKaehlerPullback

/-!
# Interchange of the two branches of the ORIGINAL node: the determinant sign

The previous CP2 naturality handles a unit rescaling of one coordinate.
The OTHER elementary transition of an ordinary node is branch exchange:
  x' = y,  y' = x.
It fixes xy - π and the genuine conormal equation df = y dx + x dy,
but acts with determinant -1 on the actual ambient pair dx,dy.

This file constructs the polynomial exchange, its induced quotient-algebra
equivalence, the genuine Kähler map and the original Ω→ω compatibility
with the FORCED negative sign in the original conormal frames.
The same sign cannot be erased by calling an arbitrary line map a
Mumford comparison. Intrinsic sheaf-level gluing beyond this transition
remains open.

These are local source candidates pending Lean compilation.
-/

@[expose] public section
noncomputable section

open ArithCoh.Mumford

namespace ArithCoh.Mumford.NodeBranchSwap

variable (R : Type*) [CommRing R]

/-- Genuine polynomial algebra automorphism exchanging x and y. -/
def polynomialSwap : NodeAmbient R ≃ₐ[R] NodeAmbient R :=
  MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)

/-- The ORIGINAL nodal defining equation is invariant under branch swap. -/
theorem polynomialSwap_equation (π : R) :
    polynomialSwap R (nodeEquation R π) = nodeEquation R π := by
  simp [polynomialSwap, nodeEquation, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_C, mul_comm]

/-- Actual algebra equivalence of the original nodal hypersurface. -/
def nodeSwap (π : R) : NodeRing R π ≃ₐ[R] NodeRing R π :=
  Ideal.quotientEquivAlg (Ideal.span {nodeEquation R π})
    (Ideal.span {nodeEquation R π}) (polynomialSwap R) (by
      rw [Ideal.map_span, Set.image_singleton, polynomialSwap_equation])

@[simp] theorem nodeSwap_x (π : R) :
    nodeSwap R π (nodeX R π) = nodeY R π := by
  simp [nodeSwap, nodeX, nodeY, polynomialSwap]

@[simp] theorem nodeSwap_y (π : R) :
    nodeSwap R π (nodeY R π) = nodeX R π := by
  simp [nodeSwap, nodeX, nodeY, polynomialSwap]

/-- The conormal equation is genuinely fixed: its original coordinates
(y,x) map to (x,y) and the two form-basis vectors are interchanged. -/
theorem conormalGenerator_swap_repr (π : R) :
    (nodeSwap R π ((formsBasis R π).repr (nodeDf R π) 1),
      nodeSwap R π ((formsBasis R π).repr (nodeDf R π) 0)) =
    ((formsBasis R π).repr (nodeDf R π) 0,
      (formsBasis R π).repr (nodeDf R π) 1) := by
  simp [formsBasis_repr_nodeDf, nodeSwap_x, nodeSwap_y]

/-- On the ORIGINAL ambient two-form generator, transposition has
determinant -1 (including in residue characteristic 2, where -1=1). -/
theorem ambientDeterminant_swap (π : R) :
    (formsBasis R π).det
      ![(formsBasis R π) 1, (formsBasis R π) 0] =
        -(1 : NodeRing R π) := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two]

/-- The actual Kähler pullback of the coordinate-ring automorphism.
No arbitrary differential map is supplied. -/
def kahlerSwap (π : R) :
    Ω[NodeRing R π⁄R] →ₗ[R] Ω[NodeRing R π⁄R] := by
  letI : Algebra (NodeRing R π) (NodeRing R π) :=
    (nodeSwap R π).toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower R (NodeRing R π) (NodeRing R π) :=
    IsScalarTower.of_algHom (nodeSwap R π).toAlgHom
  exact (KaehlerDifferential.map R R (NodeRing R π) (NodeRing R π)).restrictScalars R

theorem kahlerSwap_dx (π : R) :
    kahlerSwap R π (D R (NodeRing R π) (nodeX R π)) =
      D R (NodeRing R π) (nodeY R π) := by
  letI : Algebra (NodeRing R π) (NodeRing R π) :=
    (nodeSwap R π).toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower R (NodeRing R π) (NodeRing R π) :=
    IsScalarTower.of_algHom (nodeSwap R π).toAlgHom
  change KaehlerDifferential.map R R (NodeRing R π) (NodeRing R π)
    (D R (NodeRing R π) (nodeX R π)) = _
  rw [KaehlerDifferential.map_D]
  change D R (NodeRing R π) (nodeSwap R π (nodeX R π)) = _
  rw [nodeSwap_x]

theorem kahlerSwap_dy (π : R) :
    kahlerSwap R π (D R (NodeRing R π) (nodeY R π)) =
      D R (NodeRing R π) (nodeX R π) := by
  letI : Algebra (NodeRing R π) (NodeRing R π) :=
    (nodeSwap R π).toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower R (NodeRing R π) (NodeRing R π) :=
    IsScalarTower.of_algHom (nodeSwap R π).toAlgHom
  change KaehlerDifferential.map R R (NodeRing R π) (NodeRing R π)
    (D R (NodeRing R π) (nodeY R π)) = _
  rw [KaehlerDifferential.map_D]
  change D R (NodeRing R π) (nodeSwap R π (nodeY R π)) = _
  rw [nodeSwap_y]

theorem kahlerSwap_smul (π : R)
    (a : NodeRing R π) (z : Ω[NodeRing R π⁄R]) :
    kahlerSwap R π (a • z) = nodeSwap R π a • kahlerSwap R π z := by
  letI : Algebra (NodeRing R π) (NodeRing R π) :=
    (nodeSwap R π).toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower R (NodeRing R π) (NodeRing R π) :=
    IsScalarTower.of_algHom (nodeSwap R π).toAlgHom
  change KaehlerDifferential.map R R (NodeRing R π) (NodeRing R π)
    (a • z) = _
  rw [map_smul]
  rfl

theorem kahlerSwap_formsCoord (π : R) (p : NodeRing R π × NodeRing R π) :
    kahlerSwap R π (nodeFormsCoord R π p) =
      nodeFormsCoord R π (nodeSwap R π p.2, nodeSwap R π p.1) := by
  rw [nodeFormsCoord_apply, nodeFormsCoord_apply,
    map_add, kahlerSwap_smul, kahlerSwap_smul,
    kahlerSwap_dx, kahlerSwap_dy]
  ac_rfl

/-- The dualizing transport in the original conormal frame MUST
carry a minus sign, since the ambient determinant flips but df does not.
This definition is via the original nodeOmegaEquiv, not a new line. -/
def omegaSwap (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0) :
    NodeOmega R π →ₗ[R] NodeOmega R π :=
  ((nodeOmegaEquiv hπ).symm.restrictScalars R).comp
    ((- (nodeSwap R π).toAlgHom.toLinearMap).comp
      ((nodeOmegaEquiv hπ).restrictScalars R))

theorem omegaSwap_frame_coordinate (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0) (z : NodeOmega R π) :
    nodeOmegaEquiv hπ (omegaSwap R π hπ z) =
      -nodeSwap R π (nodeOmegaEquiv hπ z) := by
  simp [omegaSwap, LinearMap.comp_apply]

/-- The ORIGINAL Ω→ω canonical map is natural for branch exchange,
with exactly the determinant sign forced by the original frames. -/
theorem nodeCanonicalMap_swap_coord (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (p : NodeRing R π × NodeRing R π) :
    omegaSwap R π hπ (nodeCanonicalMap R π (nodeFormsCoord R π p)) =
      nodeCanonicalMap R π (kahlerSwap R π (nodeFormsCoord R π p)) := by
  apply (nodeOmegaEquiv hπ).injective
  rw [omegaSwap_frame_coordinate, nodeOmegaEquiv_canonical_coord hπ,
    kahlerSwap_formsCoord, nodeOmegaEquiv_canonical_coord hπ]
  simp only [ArithCoh.nodeCotangentMap_apply, map_sub, map_mul,
    nodeSwap_x, nodeSwap_y]
  ring

/-- All original node differentials are generated by dx,dy, so naturality
holds on the complete genuine Kähler module, not only coefficients. -/
theorem nodeCanonicalMap_swap (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (z : Ω[NodeRing R π⁄R]) :
    omegaSwap R π hπ (nodeCanonicalMap R π z) =
      nodeCanonicalMap R π (kahlerSwap R π z) := by
  obtain ⟨p, rfl⟩ := (nodeFormsCoord_surjective (R := R) (π := π)) z
  exact nodeCanonicalMap_swap_coord R π hπ p

/-- Swapping the original polynomial variables twice is the identity. -/
theorem polynomialSwap_twice (p : NodeAmbient R) :
    polynomialSwap R (polynomialSwap R p) = p := by
  have h : (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2) ∘
      (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2) = (id : Fin 2 → Fin 2) := by
    funext i
    exact Equiv.swap_apply_self (0 : Fin 2) 1 i
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) = p
  rw [MvPolynomial.rename_rename, h, MvPolynomial.rename_id_apply]

/-- The algebra equivalence of the original nodal equation is an involution. -/
theorem nodeSwap_twice (π : R) (z : NodeRing R π) :
    nodeSwap R π (nodeSwap R π z) = z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {nodeEquation R π}))
    (polynomialSwap_twice R p)
  simpa only [nodeSwap, Ideal.quotientEquivAlg_mk] using h

/-- The sign is coherent: the actual Kähler chart swap squares to one. -/
theorem kahlerSwap_twice (π : R) (z : Ω[NodeRing R π⁄R]) :
    kahlerSwap R π (kahlerSwap R π z) = z := by
  obtain ⟨p, rfl⟩ := (nodeFormsCoord_surjective (R := R) (π := π)) z
  rw [kahlerSwap_formsCoord, kahlerSwap_formsCoord]
  simp only [nodeSwap_twice]

/-- The normalized dualizing map also squares to one: (-1)²=1,
and the underlying nodal algebra involution squares to one. -/
theorem omegaSwap_twice (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0) (z : NodeOmega R π) :
    omegaSwap R π hπ (omegaSwap R π hπ z) = z := by
  apply (nodeOmegaEquiv hπ).injective
  rw [omegaSwap_frame_coordinate, omegaSwap_frame_coordinate]
  simp only [map_neg, nodeSwap_twice, neg_neg]

end ArithCoh.Mumford.NodeBranchSwap
