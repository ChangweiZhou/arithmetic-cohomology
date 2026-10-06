module
public import RequestProject.DRR.CauchyBinet
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators Set.powersetCard
namespace ArithCoh.Parshin.Envelope

/-- Exterior-power functoriality for arbitrary compositions, over a
commutative ring. No identity or determinant formula is assumed. -/
theorem det_composite {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {n m : ℕ} (b : Module.Basis (Fin n) K V) (x : Fin m → V)
    (f : Fin m → Module.Dual K V) :
    b.det (fun i => ∑ k, f k (b i) • x k) =
      ∑ s : Set.powersetCard (Fin m) n,
        b.dualBasis.det (fun i => f (Set.powersetCard.ofFinEmbEquiv.symm s i)) *
          b.det (fun i => x (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  classical
  let W := Fin m → K
  let ιK : V →ₗ[K] W := LinearMap.pi f
  let πK : W →ₗ[K] V := Fintype.linearCombination K x
  let bW : Module.Basis (Fin m) K W := Pi.basisFun K (Fin m)
  let ω : ⋀[K]^n V := exteriorPower.ιMulti K n b
  let B := bW.exteriorPower n
  let a : Set.powersetCard (Fin m) n → Fin n → Fin m :=
    fun s i => Set.powersetCard.ofFinEmbEquiv.symm s i
  have h2 : ∀ s, B.repr (exteriorPower.map n ιK ω) s =
      (Matrix.of fun i j => f (a s j) (b i)).det := by
    intro s
    rw [exteriorPower.basis_repr_apply, show ω = exteriorPower.ιMulti K n b from rfl,
      exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
    rfl
  have h3 : ∀ s, exteriorPower.map n πK (B s) = exteriorPower.ιMulti K n (fun i => x (a s i)) := by
    intro s
    rw [exteriorPower.basis_apply]
    unfold exteriorPower.ιMulti_family
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext i
    show Fintype.linearCombination K x (Pi.basisFun K (Fin m) (a s i)) = x (a s i)
    rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
  have hsum : exteriorPower.map n ιK ω = ∑ s, (B.repr (exteriorPower.map n ιK ω) s) • B s :=
    (B.sum_repr _).symm
  have key : exteriorPower.map n πK (exteriorPower.map n ιK ω) = ∑ s, (Matrix.of fun i j => f (a s j) (b i)).det •
      exteriorPower.ιMulti K n (fun i => x (a s i)) := by
    calc exteriorPower.map n πK (exteriorPower.map n ιK ω) = exteriorPower.map n πK (∑ s, (B.repr (exteriorPower.map n ιK ω) s) • B s) := by
          rw [← hsum]
      _ = ∑ s, (B.repr (exteriorPower.map n ιK ω) s) • exteriorPower.map n πK (B s) := by
          rw [map_sum]
          exact Finset.sum_congr rfl (fun s _ => map_smul _ _ _)
      _ = _ := by
          apply Finset.sum_congr rfl
          intro s _
          rw [h2, h3]
  have hfin := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) key
  rw [show ω = exteriorPower.ιMulti K n b from rfl,
    exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_sum] at hfin
  change b.det (fun i => ∑ k, f k (b i) • x k) = _ at hfin
  rw [hfin]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, smul_eq_mul]
  congr 1
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply]
  rfl

/-- The canonical increasing selection of a subset of columns. -/
def selection {r m : ℕ} (s : Set.powersetCard (Fin m) r) : Fin r → Fin m :=
  Set.powersetCard.ofFinEmbEquiv.symm s

/-- Rectangular Cauchy--Binet, including r>m (empty sum). -/
theorem rectangular_cauchy_binet {R : Type*} [CommRing R] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) R) (B : Matrix (Fin m) (Fin r) R) :
    (A*B).det = ∑ s : Set.powersetCard (Fin m) r,
      (A.submatrix id (selection s)).det * (B.submatrix (selection s) id).det := by
  let b : Module.Basis (Fin r) R (Fin r → R) := Pi.basisFun R (Fin r)
  let x : Fin m → (Fin r → R) := fun k i => A i k
  let f : Fin m → Module.Dual R (Fin r → R) :=
    fun k => (LinearMap.proj k).comp B.mulVecLin
  have hh := det_composite b x f
  have hf (k : Fin m) (j : Fin r) : f k (b j)=B k j := by
    simp [f,b,Pi.basisFun_apply,Matrix.mulVec_single_one]
  have hl : b.det (fun j => ∑ k, f k (b j) • x k)=(A*B).det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    change (∑ k, f k (b j) • x k) i=(A*B) i j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hf,x,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [← hl,hh]
  apply Finset.sum_congr rfl
  intro t _
  have h1 : b.det (fun i => x (selection t i))=(A.submatrix id (selection t)).det := by
    rw [Module.Basis.det_apply]
    congr 1
  have h2 : b.dualBasis.det (fun i => f (selection t i))=(B.submatrix (selection t) id).det := by
    rw [Module.Basis.det_apply]
    have he : b.dualBasis.toMatrix (fun i => f (selection t i)) =
        (B.submatrix (selection t) id).transpose := by
      ext i j
      simp [Module.Basis.toMatrix_apply,Module.Basis.dualBasis_repr,hf,Matrix.submatrix_apply]
    rw [he,Matrix.det_transpose]
  change b.dualBasis.det (fun i => f (selection t i)) * b.det (fun i => x (selection t i)) = _
  rw [h1,h2,mul_comm]
end ArithCoh.Parshin.Envelope
