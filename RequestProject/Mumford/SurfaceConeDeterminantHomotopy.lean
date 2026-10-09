module

public import RequestProject.Mumford.SurfaceConeHomotopy
public import RequestProject.Mumford.FourTermDeterminantCoordinates
public import RequestProject.SerreLambda.IntegralDualDeterminantNaturality

/-! The actual three-term cone determinant is unchanged by an original chain homotopy. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.SurfaceConeDeterminantHomotopy
open SerreLambda DRR DRR.InsertionMaps SurfaceFiniteModel SurfaceAcyclicConeDeterminant
  SurfaceConeHomotopy FourTermDeterminantCoordinates SurfaceDeterminantInsertion

section Parity
variable {R A B Z Z' C D : Type*} [Field R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup Z] [Module R Z] [AddCommGroup Z'] [Module R Z']
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- A genuine pair of commuting split rows gives the actual parity-map square. -/
theorem parityEquiv_intertwines (e0 : (A × Z) ≃ₗ[R] B) (e1 : (Z × D) ≃ₗ[R] C)
    (e0' : (A × Z') ≃ₗ[R] B) (e1' : (Z' × D) ≃ₗ[R] C)
    (β : B ≃ₗ[R] B) (γ : Z ≃ₗ[R] Z') (δ : C ≃ₗ[R] C)
    (h0 : e0.trans β = ((LinearEquiv.refl R A).prodCongr γ).trans e0')
    (h1 : e1.trans δ = (γ.prodCongr (LinearEquiv.refl R D)).trans e1') :
    ((LinearEquiv.refl R A).prodCongr δ).trans (parityEquiv e0' e1') =
      (parityEquiv e0 e1).trans (β.prodCongr (LinearEquiv.refl R D)) := by
  have hs (c : C) : e1'.symm (δ c) = (γ (e1.symm c).1,(e1.symm c).2) := by
    apply e1'.injective
    rw [LinearEquiv.apply_symm_apply]
    simpa only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply] using
      congrArg (fun e => e (e1.symm c)) h1
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, parityEquiv_apply]
  rw [hs]
  apply Prod.ext
  · simpa only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply] using
      (congrArg (fun e => e (x.1,(e1.symm x.2).1)) h0).symm
  · rfl

end Parity

universe u
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

section Product
variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- Actual product-frame coordinates turn base change into the genuine tensor/product map. -/
theorem productFrame_determinant (a : IntegralDeterminantData R K A)
    (b : IntegralDeterminantData R K B) (β : (A × B) ≃ₗ[R] A × B) :
    determinantScalar (productFrame a b).basis (productFrame a b).basis
      (baseChangeEquiv (K := K) β) =
      determinantScalar (finProdBasis a.basis b.basis) (finProdBasis a.basis b.basis)
        (genericProdEquiv (K := K) β) := by
  change determinantScalar
    ((finProdBasis a.basis b.basis).map (genericRowSplit (K := K) (LinearEquiv.refl R (A × B))))
    ((finProdBasis a.basis b.basis).map (genericRowSplit (K := K) (LinearEquiv.refl R (A × B))))
    (baseChangeEquiv (K := K) β) = _
  rw [determinantScalar_map_coordinates]
  congr 1
  unfold genericRowSplit genericProdEquiv
  simp only [baseChangeEquiv_refl, LinearEquiv.trans_refl, LinearEquiv.symm_symm]
  rfl

end Product

variable {P0 P1 P2 Q0 Q1 Q2 : Type u}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P2] [Module R P2] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1] [AddCommGroup Q2] [Module R Q2]
  [Module.Finite R Q1] [Module.Finite R P2]
  {p0 : P0 →ₗ[R] P1} {p1 : P1 →ₗ[R] P2}
  {q0 : Q0 →ₗ[R] Q1} {q1 : Q1 →ₗ[R] Q2}
  {f g : ThreeTermHom p0 p1 q0 q1}
  (H : ThreeTermHomotopy f g) (hp : p1 ∘ₗ p0 = 0) (hq : q1 ∘ₗ q0 = 0)
  (hf01 : IsQuasiIso (f.cyclesHom hp hq)) (hf2 : Function.Bijective f.H2map)
  (hg01 : IsQuasiIso (g.cyclesHom hp hq)) (hg2 : Function.Bijective g.H2map)
  (a0 : IntegralDeterminantData R K P0) (a1 : IntegralDeterminantData R K P1)
  (a2 : IntegralDeterminantData R K P2) (b0 : IntegralDeterminantData R K Q0)
  (b1 : IntegralDeterminantData R K Q1) (b2 : IntegralDeterminantData R K Q2)

include H in
/-- The determinant scalar of an actual three-term quasi-isomorphism depends only on its homotopy class. -/
theorem coneDeterminantScalar_homotopy
    (s0 : (coneLeftRow hp hq f hf01 hf2).Section) (s1 : (coneRightRow f hf2).Section)
    (t0 : (coneLeftRow hp hq g hg01 hg2).Section) (t1 : (coneRightRow g hg2).Section) :
    coneDeterminantScalar hp hq g hg01 hg2 a0 a1 a2 b0 b1 b2 t0 t1 =
      coneDeterminantScalar hp hq f hf01 hf2 a0 a1 a2 b0 b1 b2 s0 s1 := by
  let E0 := coneLeftRow hp hq f hf01 hf2
  let E1 := coneRightRow f hf2
  let E0' := coneLeftRow hp hq g hg01 hg2
  let E1' := coneRightRow g hg2
  let ts0 := transportedSection E0 E0' (coneShear0 H) (coneCycleEquiv H)
    (coneLeftRow_quotient H hp hq hf01 hf2 hg01 hg2) s0
  let ts1 := transportedSection E1 E1' (coneShear1 H) (LinearEquiv.refl R Q2)
    (coneRightRow_quotient H hf2 hg2) s1
  rw [coneDeterminantScalar_section_independent hp hq g hg01 hg2
    a0 a1 a2 b0 b1 b2 ts0 t0 ts1 t1]
  let a := a0.basis
  let b := (productFrame b0 a1).basis
  let c := (productFrame b1 a2).basis
  let d := b2.basis
  let eF := parityEquiv (genericRowSplit (K := K) (E0.split s0))
    (genericRowSplit (K := K) (E1.split s1))
  let eG := parityEquiv (genericRowSplit (K := K) (E0'.split ts0))
    (genericRowSplit (K := K) (E1'.split ts1))
  let U := (LinearEquiv.refl K (K ⊗[R] P0)).prodCongr
    (baseChangeEquiv (K := K) (coneShear1 H))
  let V := (baseChangeEquiv (K := K) (coneShear0 H)).prodCongr
    (LinearEquiv.refl K (K ⊗[R] Q2))
  have he : U.trans eG = eF.trans V := by
    apply parityEquiv_intertwines
    · simpa only [baseChangeEquiv_refl] using
        genericSplit_naturality E0 E0' (LinearEquiv.refl R P0) (coneShear0 H)
          (coneCycleEquiv H) (coneLeftRow_injection H hp hq hf01 hf2 hg01 hg2)
          (coneLeftRow_quotient H hp hq hf01 hf2 hg01 hg2) s0
    · simpa only [baseChangeEquiv_refl] using
        genericSplit_naturality E1 E1' (coneCycleEquiv H) (coneShear1 H)
          (LinearEquiv.refl R Q2) (coneRightRow_injection H hf2 hg2)
          (coneRightRow_quotient H hf2 hg2) s1
  have hU : determinantScalar (finProdBasis a c) (finProdBasis a c) U = 1 := by
    dsimp only [U]
    rw [finProdBasis, determinantScalar_reindex, determinantScalar_prod,
      determinantScalar_refl]
    change 1 * determinantScalar (productFrame b1 a2).basis (productFrame b1 a2).basis
      (baseChangeEquiv (K := K) (coneShear1 H)) = 1
    rw [productFrame_determinant, coneShear1_determinant H a2 b1, one_mul]
  have hV : determinantScalar (finProdBasis b d) (finProdBasis b d) V = 1 := by
    dsimp only [V]
    rw [finProdBasis, determinantScalar_reindex, determinantScalar_prod,
      determinantScalar_refl]
    change determinantScalar (productFrame b0 a1).basis (productFrame b0 a1).basis
      (baseChangeEquiv (K := K) (coneShear0 H)) * 1 = 1
    rw [productFrame_determinant, coneShear0_determinant H a1 b0, mul_one]
  have hr : a0.rank + (productFrame b1 a2).rank = (productFrame b0 a1).rank + b2.rank := by
    have h0 := rowRankEquality a0 (productFrame b0 a1) (coneCycleFrame f) E0 s0
    have h1 := rowRankEquality (coneCycleFrame f) (productFrame b1 a2) b2 E1 s1
    omega
  have hd := congrArg (fun e => determinantScalar
    ((finProdBasis a c).reindex (finCongr hr)) (finProdBasis b d) e) he
  change determinantScalar ((finProdBasis a c).reindex (finCongr hr)) (finProdBasis b d)
    (U.trans eG) = determinantScalar ((finProdBasis a c).reindex (finCongr hr))
      (finProdBasis b d) (eF.trans V) at hd
  rw [determinantScalar_fin_trans (finProdBasis a c) (finProdBasis a c)
      (finProdBasis b d) rfl hr,
    determinantScalar_fin_trans (finProdBasis a c) (finProdBasis b d)
      (finProdBasis b d) hr rfl] at hd
  simp only [finCongr_refl, Module.Basis.reindex_refl, hU, hV, mul_one, one_mul] at hd
  dsimp only [eG,eF,a,b,c,d] at hd
  rw [← genericParityEquiv E0 E1 s0 s1, ← genericParityEquiv E0' E1' ts0 ts1] at hd
  rw [integralParityEquiv_determinant E0 E1 a0 (productFrame b0 a1) (coneCycleFrame f)
      (productFrame b1 a2) b2 s0 s1,
    integralParityEquiv_determinant E0' E1' a0 (productFrame b0 a1) (coneCycleFrame g)
      (productFrame b1 a2) b2 ts0 ts1] at hd
  exact hd

include H in
/-- The actual integral determinant-line equivalence is unchanged by chain homotopy. -/
theorem coneDeterminantTransport_homotopy
    (s0 : (coneLeftRow hp hq f hf01 hf2).Section) (s1 : (coneRightRow f hf2).Section)
    (t0 : (coneLeftRow hp hq g hg01 hg2).Section) (t1 : (coneRightRow g hg2).Section) :
    coneDeterminantTransport hp hq g hg01 hg2 a0 a1 a2 b0 b1 b2 t0 t1 =
      coneDeterminantTransport hp hq f hf01 hf2 a0 a1 a2 b0 b1 b2 s0 s1 := by
  apply LinearEquiv.ext
  intro x
  apply (surfaceCoordinates b0.lattice b1.lattice b2.lattice).injective
  apply Subtype.ext
  rw [coneDeterminantTransport_coordinate, coneDeterminantTransport_coordinate,
    coneDeterminantScalar_homotopy H hp hq hf01 hf2 hg01 hg2 a0 a1 a2 b0 b1 b2 s0 s1 t0 t1]

include H in
/-- Internally chosen projective cone sections give the same actual map on homotopic comparisons. -/
theorem threeTermDeterminantTransport_homotopy [Module.Projective R Q1]
    [Module.Projective R P2] [Module.Projective R Q2] :
    threeTermDeterminantTransport hp hq g hg01 hg2 a0 a1 a2 b0 b1 b2 =
      threeTermDeterminantTransport hp hq f hf01 hf2 a0 a1 a2 b0 b1 b2 := by
  unfold threeTermDeterminantTransport
  apply coneDeterminantTransport_homotopy H

end ArithCoh.Mumford.SurfaceConeDeterminantHomotopy
