import RequestProject.Deligne.IntegralExteriorContraction
import RequestProject.Deligne.Norm

/-! The EXISTING finite norm line and its actual multiplication map in
SAME native integral determinant coordinates. No second norm construction,
chosen frame or correcting scalar is supplied. -/
set_option autoImplicit false
noncomputable section
open TensorProduct exteriorPower
namespace ArithCoh.Deligne
open ArithCoh.DRR ArithCoh.SerreLambda
variable {R K B W : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [Algebra R B]
  [AddCommGroup W] [Module B W] [Module R W] [IsScalarTower R B W]
  [Module.Finite R B] [Module.Projective R B]
  [Module.Finite R W] [Module.Projective R W] {n : ℕ}

/-- SAME Deligne finite norm line, now in actual native integral determinant
lattices, using the explicit exterior comparison on both terms. -/
def integralExteriorNormEquiv
    (bB : Module.Basis (Fin n) K (K ⊗[R] B))
    (bW : Module.Basis (Fin n) K (K ⊗[R] W)) :
    normLine (R := R) B W n ≃ₗ[R]
      (detIdeal bB (canLattice R K B) →ₗ[R] detIdeal bW (canLattice R K W)) :=
  integralExteriorHomEquiv bW bB

/-- Actual normOf is EXACTLY the determinant of multiplication by w on
original integral elements, under the same native B/W coordinate maps. -/
theorem integralExteriorNormEquiv_normOf_wedge
    (bB : Module.Basis (Fin n) K (K ⊗[R] B))
    (bW : Module.Basis (Fin n) K (K ⊗[R] W)) (w : W) (v : Fin n → B) :
    (integralExteriorNormEquiv bB bW (normOf R B n w)
      (integralExteriorDeterminantEquiv bB (ιMulti R n v)) : K) =
      bW.det (fun i => (1 : K) ⊗ₜ[R] (v i • w)) := by
  change (integralExteriorDeterminantEquiv bW
    (exteriorPower.map n (mulRight R B w)
      ((integralExteriorDeterminantEquiv bB).symm
        (integralExteriorDeterminantEquiv bB (ιMulti R n v)))) : K) = _
  rw [LinearEquiv.symm_apply_apply, exteriorPower.map_apply_ιMulti,
    integralExteriorDeterminantEquiv_wedge]
  rfl

/-- The existing norm scalar law is retained by the SAME native integral
comparison, without an independent normalization or chosen local frame. -/
theorem integralExteriorNormEquiv_normOf_smul
    (bB : Module.Basis (Fin n) K (K ⊗[R] B))
    (bW : Module.Basis (Fin n) K (K ⊗[R] W))
    (hB : HasRank (R := R) B n) (b : B) (w : W) :
    integralExteriorNormEquiv bB bW (normOf R B n (b • w)) =
      Nm hB b • integralExteriorNormEquiv bB bW (normOf R B n w) := by
  rw [normOf_smul hB, map_smul]

section Transport
variable {W' : Type*} [AddCommGroup W'] [Module B W'] [Module R W']
  [IsScalarTower R B W'] [Module.Finite R W'] [Module.Projective R W']

/-- WHOLE existing normMap agrees with normalized native determinant
transport along the SAME coefficient equivalence. -/
theorem integralExteriorNormEquiv_transport
    (bB : Module.Basis (Fin n) K (K ⊗[R] B))
    (bW : Module.Basis (Fin n) K (K ⊗[R] W))
    (bW' : Module.Basis (Fin n) K (K ⊗[R] W'))
    (e : W ≃ₗ[B] W') (q : normLine (R := R) B W n) :
    integralExteriorNormEquiv bB bW' (normMap (R := R) (n := n) e.toLinearMap q) =
      (integralDeterminantEquiv bW bW'
        (baseChangeEquiv (K := K) (e.restrictScalars R))
        (canLattice R K W) (canLattice R K W')
        (canLattice_map_baseChangeEquiv (e.restrictScalars R))).toLinearMap.comp
        (integralExteriorNormEquiv bB bW q) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (integralExteriorDeterminantEquiv bB).surjective y
  change integralExteriorDeterminantEquiv bW'
    (exteriorPower.map n (e.toLinearMap.restrictScalars R)
      (q ((integralExteriorDeterminantEquiv bB).symm
        (integralExteriorDeterminantEquiv bB x)))) =
    integralDeterminantEquiv bW bW'
      (baseChangeEquiv (K := K) (e.restrictScalars R))
      (canLattice R K W) (canLattice R K W')
      (canLattice_map_baseChangeEquiv (e.restrictScalars R))
      (integralExteriorDeterminantEquiv bW
        (q ((integralExteriorDeterminantEquiv bB).symm
          (integralExteriorDeterminantEquiv bB x))))
  rw [LinearEquiv.symm_apply_apply]
  exact (integralExteriorDeterminantEquiv_transport bW bW' (e.restrictScalars R) (q x)).symm

end Transport
private theorem nativeReferenceChange {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Module.Projective R V]
    (b b' : Module.Basis (Fin n) K (K ⊗[R] V)) (x : ⋀[R]^n V) :
    integralDeterminantBasisChange b b' (canLattice R K V)
      (integralExteriorDeterminantEquiv b x) = integralExteriorDeterminantEquiv b' x := by
  have hc : integralExteriorCoordinate b' = b'.det b • integralExteriorCoordinate b := by
    apply LinearMap.ext_on (ιMulti_span R n V)
    rintro _ ⟨v, rfl⟩
    change integralExteriorCoordinate b' (ιMulti R n v) =
      b'.det b * integralExteriorCoordinate b (ιMulti R n v)
    rw [integralExteriorCoordinate_wedge, integralExteriorCoordinate_wedge]
    exact determinantScalar_mul_det b b' (LinearEquiv.refl K _) _
  apply Subtype.ext
  rw [integralDeterminantBasisChange_apply, integralExteriorDeterminantEquiv_coe,
    integralExteriorDeterminantEquiv_coe]
  exact (LinearMap.congr_fun hc x).symm

/-- WHOLE reference-basis covariance in BOTH native determinant terms.
The actual norm map is fixed; both coordinate changes are the existing
normalized native basis-change maps, not arbitrary line isomorphisms. -/
theorem integralExteriorNormEquiv_reference_square
    (bB bB' : Module.Basis (Fin n) K (K ⊗[R] B))
    (bW bW' : Module.Basis (Fin n) K (K ⊗[R] W))
    (q : normLine (R := R) B W n) :
    (integralDeterminantBasisChange bW bW' (canLattice R K W)).toLinearMap.comp
      (integralExteriorNormEquiv bB bW q) =
    (integralExteriorNormEquiv bB' bW' q).comp
      (integralDeterminantBasisChange bB bB' (canLattice R K B)).toLinearMap := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (integralExteriorDeterminantEquiv bB).surjective y
  change integralDeterminantBasisChange bW bW' (canLattice R K W)
    (integralExteriorDeterminantEquiv bW
      (q ((integralExteriorDeterminantEquiv bB).symm
        (integralExteriorDeterminantEquiv bB x)))) =
    integralExteriorNormEquiv bB' bW' q
      (integralDeterminantBasisChange bB bB' (canLattice R K B)
        (integralExteriorDeterminantEquiv bB x))
  rw [LinearEquiv.symm_apply_apply, nativeReferenceChange, nativeReferenceChange]
  change _ = integralExteriorDeterminantEquiv bW'
    (q ((integralExteriorDeterminantEquiv bB').symm (integralExteriorDeterminantEquiv bB' x)))
  rw [LinearEquiv.symm_apply_apply]

end ArithCoh.Deligne
