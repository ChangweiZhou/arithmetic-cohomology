module

public import RequestProject.DRR.InsertionMaps.Naturality
public import RequestProject.SerreLambda.IntegralModelDeterminant

/-!
# Normalized cone transport for an actual isomorphism on terms

Both generic frames are transported along the original integral term maps.
The cone determinant and its graded correction cancel exactly. This is an
identity of integral determinant maps, with no cohomology vanishing premise.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  {P0 P1 Q0 Q1 : Type u}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  (α : P0 ≃ₗ[R] Q0) (β : P1 ≃ₗ[R] Q1)
  (h : dQ ∘ₗ α.toLinearMap = β.toLinearMap ∘ₗ dP)

/-- The original degreewise integral isomorphism as a chain map. -/
def termIsoHom : TwoTermHom dP dQ where
  f0 := α.toLinearMap
  f1 := β.toLinearMap
  comm := h

theorem termIsoHom_isQuasiIso : IsQuasiIso (termIsoHom α β h) :=
  isQuasiIso_of_bijective _ α.bijective β.bijective

/-- An explicit integral cone section supplied by the degree-one inverse. -/
def termIsoConeSection : IntegralConeSection (termIsoHom α β h) :=
  ⟨LinearMap.inl R P1 Q0 ∘ₗ β.symm.toLinearMap, by
    ext q
    change β (β.symm q) + dQ 0 = q
    simp⟩

/-- The actual ordered cone is triangular, even for a nonzero differential. -/
theorem termIsoCone_apply (p : P0) (q : Q1) :
    orderedIntegralConeSplit (termIsoHom α β h) (termIsoHom_isQuasiIso α β h)
      (termIsoConeSection α β h) (p,q) = (α p, β.symm q - dP p) := by
  simp [orderedIntegralConeSplit, integralConeSplit_apply, termIsoConeSection,
    termIsoHom, coneIn, sub_eq_add_neg, add_comm]

/-- Factor the actual cone into term isomorphisms and an integral shear. -/
theorem termIsoCone_factor :
    orderedIntegralConeSplit (termIsoHom α β h) (termIsoHom_isQuasiIso α β h)
      (termIsoConeSection α β h) =
    (α.prodCongr β.symm).trans
      ((LinearEquiv.prodComm R Q0 P1).trans
        ((upperShear (-(dP ∘ₗ α.symm.toLinearMap))).trans
          (LinearEquiv.prodComm R P1 Q0))) := by
  apply LinearEquiv.ext
  rintro ⟨p,q⟩
  rw [termIsoCone_apply]
  simp [upperShear, sub_eq_add_neg]

section ArbitraryFrames
variable {V : Type*} [AddCommGroup V] [Module K V]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The determinant of an actual endomorphism is independent of coordinates. -/
theorem determinantScalar_same_basis (a : Module.Basis ι K V)
    (b : Module.Basis κ K V) (e : V ≃ₗ[K] V) :
    determinantScalar a a e = determinantScalar b b e := by
  unfold determinantScalar
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have ha : a.toMatrix (fun i => e (a i)) = LinearMap.toMatrix a a e.toLinearMap := by
    ext i j
    simp [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  have hb : b.toMatrix (fun i => e (b i)) = LinearMap.toMatrix b b e.toLinearMap := by
    ext i j
    simp [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  rw [ha,hb]
  exact LinearMap.det_toMatrix_eq_det_toMatrix a b e.toLinearMap

variable {A C : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup C] [Module R C]

/-- An integral triangular shear has determinant one in any generic frame
of the actual product module, not only in a specially selected product basis. -/
theorem baseChange_upperShear_det
    (a : IntegralDeterminantData R K A) (c : IntegralDeterminantData R K C)
    (b : IntegralDeterminantData R K (A × C)) (u : C →ₗ[R] A) :
    determinantScalar b.basis b.basis (baseChangeEquiv (K := K) (upperShear u)) = 1 := by
  let t := TensorProduct.prodRight R K K A C
  let p := finProdBasis a.basis c.basis
  rw [determinantScalar_same_basis b.basis (p.map t.symm)]
  have he : determinantScalar (p.map t.symm) (p.map t.symm)
      (baseChangeEquiv (K := K) (upperShear u)) =
      determinantScalar p p (genericProdEquiv (K := K) (upperShear u)) := by
    unfold determinantScalar
    rw [Module.Basis.det_map]
    congr 1
  rw [he, genericProdEquiv_upperShear]
  dsimp only [p]
  rw [finProdBasis,
    determinantScalar_reindex, determinantScalar_upperShear]

end ArbitraryFrames

section IdentityDegreeOne
variable {dP' dQ' : P0 →ₗ[R] P1}
  (e : P0 ≃ₗ[R] P0) (he : dQ' ∘ₗ e.toLinearMap = dP')
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)

/-- The ordered cone of an identity-in-degree-one isomorphism is the
identity cone followed by its actual degree-zero map. -/
theorem termIsoCone_generic_identityOne :
    genericProdEquiv (K := K) (orderedIntegralConeSplit
      (termIsoHom (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoHom_isQuasiIso (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoConeSection (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))) =
    (lowerShear (-(dP'.baseChange K))).trans
      ((baseChangeEquiv (K := K) e).prodCongr (LinearEquiv.refl K (K ⊗[R] P1))) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k p
    have hh := genericProdEquiv_tmul (K := K) (orderedIntegralConeSplit
      (termIsoHom (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoHom_isQuasiIso e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoConeSection e (LinearEquiv.refl R P1) (by simpa using he))) k p (0 : P1)
    simpa [termIsoCone_apply, lowerShear_apply, baseChangeEquiv, TensorProduct.tmul_neg]
      using hh
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k q
    have hh := genericProdEquiv_tmul (K := K) (orderedIntegralConeSplit
      (termIsoHom (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoHom_isQuasiIso e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoConeSection e (LinearEquiv.refl R P1) (by simpa using he))) k (0 : P0) q
    simpa [termIsoCone_apply, lowerShear_apply, baseChangeEquiv] using hh

/-- A determinant-one integral degree-zero change contributes exactly one
in the normalized cone, independently of its nonzero differential. -/
theorem termIsoConeScalar_identityOne
    (hdet : determinantScalar p0.basis p0.basis (baseChangeEquiv (K := K) e) = 1) :
    integralConeScalar p0 p1 p0 p1
      (termIsoHom (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoHom_isQuasiIso (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoConeSection (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he)) = 1 := by
  unfold integralConeScalar
  simp only [finCongr_refl, Module.Basis.reindex_refl]
  rw [termIsoCone_generic_identityOne e he]
  rw [determinantScalar_trans (finProdBasis p0.basis p1.basis)
    (finProdBasis p0.basis p1.basis), finProdBasis,
    determinantScalar_reindex, determinantScalar_prod,
    determinantScalar_refl, hdet, one_mul,
    determinantScalar_reindex, determinantScalar_lowerShear]
  simp

variable [FaithfulSMul R K] [Module.Projective R P1]

/-- The full normalized integral determinant map, including its cone sign,
is literally the identity for a determinant-one degree-zero change. -/
theorem termIsoDetTransport_identityOne
    (hdet : determinantScalar p0.basis p0.basis (baseChangeEquiv (K := K) e) = 1) :
    twoTermDetTransport p0 p1 p0 p1
      (termIsoHom (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))
      (termIsoHom_isQuasiIso (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he)) =
        LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice) := by
  unfold twoTermDetTransport
  rw [integralTwoTermDeterminantTransport_section_independent p0 p1 p0 p1
    _ _ (termIsoConeSection (dP := dP') (dQ := dQ') e (LinearEquiv.refl R P1) (by simpa using he))]
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv p0.lattice p1.lattice).injective
  apply Subtype.ext
  rw [integralTwoTermDeterminantTransport_coordinate,
    termIsoConeScalar_identityOne e he p0 p1 hdet,
    (Nat.even_mul_succ_self p1.rank).neg_one_pow]
  simp

end IdentityDegreeOne
end ArithCoh.DRR.InsertionMaps
