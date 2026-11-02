import FaltingsRRActualConeCohomology

/-! PRIVATE SOURCE ASSEMBLY. Change only the four bases in the
actual normalized ordered cone. This attaches its adapted calculation to
the original scalar-extended integral frames; no map or scalar is replaced. -/
noncomputable section
set_option autoImplicit false
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalDeterminantScalar_frames
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (b b' : Module.Basis (Fin n) ℂ V) (c c' : Module.Basis (Fin n) ℂ W)
    (e : V ≃ₗ[ℂ] W) :
    determinantScalar b c e = c.det c' * determinantScalar b' c' e * b'.det b := by
  have h := determinantScalar_trans b b' c'
    (LinearEquiv.refl ℂ V) e
  have h' := determinantScalar_trans b c' c e (LinearEquiv.refl ℂ W)
  simp only [LinearEquiv.refl_trans, determinantScalar_refl_basis] at h
  simpa only [LinearEquiv.refl_trans, LinearEquiv.trans_refl,
    determinantScalar_refl_basis, h, mul_assoc] using h'

variable {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module ℂ P0] [AddCommGroup P1] [Module ℂ P1]
  [AddCommGroup Q0] [Module ℂ Q0] [AddCommGroup Q1] [Module ℂ Q1]
  {dP : P0 →ₗ[ℂ] P1} {dQ : Q0 →ₗ[ℂ] Q1}
  (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (coneSection : IntegralConeSection f)
  {n0 n1 m0 m1 : ℕ} (hr : n0+m1=m0+n1)
  (b0 : Module.Basis (Fin n0) ℂ P0) (b1 : Module.Basis (Fin n1) ℂ P1)
  (c0 : Module.Basis (Fin m0) ℂ Q0) (c1 : Module.Basis (Fin m1) ℂ Q1)

def originalConeFrameScalar : ℂ :=
  (-1 : ℂ)^(n1*(m1+1)) *
    determinantScalar ((orderedSumBasis b0 c1).reindex (finCongr hr))
      (orderedSumBasis c0 b1) (orderedIntegralConeSplit f hf coneSection)

theorem originalConeFrameScalar_ne_zero :
    originalConeFrameScalar f hf coneSection hr b0 b1 c0 c1 ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (determinantScalar_ne_zero _ _ _)

def originalConeFrameTransport : DetLine n0 n1 P0 P1 ≃ₗ[ℂ] DetLine m0 m1 Q0 Q1 :=
  coordinateDetTransport b0 b1 c0 c1
    (Units.mk0 (originalConeFrameScalar f hf coneSection hr b0 b1 c0 c1)
      (originalConeFrameScalar_ne_zero f hf coneSection hr b0 b1 c0 c1))

theorem originalConeFrameScalar_change
    (b0' : Module.Basis (Fin n0) ℂ P0) (b1' : Module.Basis (Fin n1) ℂ P1)
    (c0' : Module.Basis (Fin m0) ℂ Q0) (c1' : Module.Basis (Fin m1) ℂ Q1) :
    originalConeFrameScalar f hf coneSection hr b0 b1 c0 c1 =
      originalConeFrameScalar f hf coneSection hr b0' b1' c0' c1' *
        (c0.det c0' * b1.det b1') * (b0'.det b0 * c1'.det c1) := by
  unfold originalConeFrameScalar
  rw [originalDeterminantScalar_frames
    ((orderedSumBasis b0 c1).reindex (finCongr hr))
    ((orderedSumBasis b0' c1').reindex (finCongr hr))
    (orderedSumBasis c0 b1) (orderedSumBasis c0' b1')]
  have hs : ((orderedSumBasis b0' c1').reindex (finCongr hr)).det
      ((orderedSumBasis b0 c1).reindex (finCongr hr)) =
        b0'.det b0 * c1'.det c1 := by
    change determinantScalar
      ((orderedSumBasis b0 c1).reindex (finCongr hr))
      ((orderedSumBasis b0' c1').reindex (finCongr hr)) (LinearEquiv.refl ℂ _) = _
    rw [determinantScalar_reindex, determinantScalar_refl_basis,
      orderedSumBasis_det_basis]
  rw [hs, orderedSumBasis_det_basis]
  ring

/-- The actual cone map, unlike its displayed scalar, is independent of all
four cochain frames. In particular the original integral frames are retained
when its adapted-coordinate calculation is used. -/
theorem originalConeFrameTransport_basis_independent
    (b0' : Module.Basis (Fin n0) ℂ P0) (b1' : Module.Basis (Fin n1) ℂ P1)
    (c0' : Module.Basis (Fin m0) ℂ Q0) (c1' : Module.Basis (Fin m1) ℂ Q1) :
    originalConeFrameTransport f hf coneSection hr b0 b1 c0 c1 =
      originalConeFrameTransport f hf coneSection hr b0' b1' c0' c1' := by
  apply LinearEquiv.ext
  intro x
  apply (detLineCoordinate c0 c1).injective
  rw [originalConeFrameTransport, coordinateDetTransport_square]
  rw [detLineCoordinate_change c0' c0 c1' c1,
    originalConeFrameTransport, coordinateDetTransport_square]
  simp only [Units.val_mk0]
  rw [originalConeFrameScalar_change f hf coneSection hr b0 b1 c0 c1 b0' b1' c0' c1',
    detLineCoordinate_change b0' b0 b1' b1]
  have h0 : b0'.det b0 * b0.det b0' = 1 :=
    determinantScalar_mul_symm b0 b0' (LinearEquiv.refl ℂ P0)
  have h1 : b1.det b1' * b1'.det b1 = 1 :=
    determinantScalar_mul_symm b1' b1 (LinearEquiv.refl ℂ P1)
  calc
    _ = (c0.det c0' * c1'.det c1) *
        (originalConeFrameScalar f hf coneSection hr b0' b1' c0' c1' *
          detLineCoordinate b0' b1' x) *
        (b0'.det b0 * b0.det b0') * (b1.det b1' * b1'.det b1) := by ring
    _ = _ := by rw [h0,h1,mul_one,mul_one]

end ArithCoh.Faltings.RiemannRochConstruction
