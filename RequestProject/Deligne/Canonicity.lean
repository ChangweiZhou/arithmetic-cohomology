import RequestProject.Deligne.MovingLemma

/-!
# Canonicity of biadditivity, part 1: the restriction isomorphisms (D3d-1)

The restriction isomorphisms of D3c-2's `biaddOfSection` are frame-independent norm cubes.

* `normCongr_normOf`, `detNorm_normOf`: the norm section `N(m) = ⋀(a ↦ a m)` under
  `normCongr` and `detNorm`.
* **`cubeNorm_eq_frames`**: D3b-2's `cubeNorm` is built from D3's frame-independent
  `normTensor`. For frames `τ` compatible with the multiplication `ι`, it equals the frame
  transport `⋀(τ_a τ_{ab}⁻¹) ⊗ ⋀(τ_b τ_𝒪⁻¹)`.
* `cubeNorm_indep`, **`frames_indep`**: hence the frame transport is the same for every frame
  family compatible with `ι`. Changing the trivializations near the divisor by units, compatibly
  with multiplication, does not change it.
* `transport_eq_cubeNorm`, **`mD_eq_cubeNorm`, `mE_eq_cubeNorm`**: the isomorphisms `mD`, `mE`
  used in `biaddOfSection` are the norm cubes of `𝒪_D = A₀/s₀` and `𝒪_{nE} = A₁/yⁿ`, conjugated
  by the chart-frame identifications `Γ(D, L_x|_D) ≅ 𝒪_D`.

Not covered here: the 𝒪_D-module structure on `Γ(D, ·)` is the one transported along the chart
frames. Independence of the moving section `s` is D3d-2/D3d-3.
-/

noncomputable section

open TensorProduct Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

section CubeFrames

variable {R : Type u} [CommRing R] [Nontrivial R] (A : Type u) [CommRing A] [Algebra R A] {v : ℕ}
  (hA : HasRank (R := R) A v) [Module.Finite R A] [Module.Projective R A]
  {Vab VO Va Vb : Type u} [AddCommGroup Vab] [Module A Vab] [Module R Vab]
  [IsScalarTower R A Vab] [AddCommGroup VO] [Module A VO] [Module R VO] [IsScalarTower R A VO]
  [AddCommGroup Va] [Module A Va] [Module R Va] [IsScalarTower R A Va] [AddCommGroup Vb]
  [Module A Vb] [Module R Vb] [IsScalarTower R A Vb]
  [Module.Finite R Vab] [Module.Projective R Vab] [Module.Finite R VO] [Module.Projective R VO]
  [Module.Finite R Va] [Module.Projective R Va] [Module.Finite R Vb] [Module.Projective R Vb]
  (hab : HasRank (R := R) Vab v) (hO : HasRank (R := R) VO v) (ha : HasRank (R := R) Va v)
  (hb : HasRank (R := R) Vb v)

omit [Nontrivial R] in
lemma normCongr_normOf {N N' : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower R A N']
    (e : N ≃ₗ[A] N') (m : N) :
    normCongr (R := R) (k := v) e (normOf R A v m) = normOf R A v (e m) := by
  refine LinearMap.ext fun z => ?_
  simp only [normCongr, normOf, LinearEquiv.arrowCongr_apply, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearEquiv.ofLinear_apply, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (exteriorPower.map v _), ← exteriorPower.map_comp]
  congr 2
  ext a
  simp

lemma detNorm_normOf {V : Type u} [AddCommGroup V] [Module A V] [Module R V]
    [IsScalarTower R A V] [Module.Finite R V] [Module.Projective R V]
    (hV : HasRank (R := R) V v) (m : V) (α : ⋀[R]^v A) :
    detNorm A hA hV (normOf R A v m α) = α ⊗ₜ normOf R A v m := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hV)
  rw [detNorm, LinearEquiv.symm_apply_eq, evalLine_tmul]

set_option maxHeartbeats 4000000 in
include hA in
/-- **The norm cube in frames**: if the frames `τ` are compatible with the multiplication
`ι : V_{ab} ⊗ V_𝒪 ≅ V_a ⊗ V_b` (`ι(τ_{ab} 1 ⊗ τ_𝒪 1) = τ_a 1 ⊗ τ_b 1`), then D3b-2's `cubeNorm`
(built from D3's frame-independent `normTensor`) is the frame transport
`⋀(τ_a τ_{ab}⁻¹) ⊗ ⋀(τ_b τ_𝒪⁻¹)`. -/
theorem cubeNorm_eq_frames (τab : A ≃ₗ[A] Vab) (τO : A ≃ₗ[A] VO) (τa : A ≃ₗ[A] Va)
    (τb : A ≃ₗ[A] Vb) (ι : Vab ⊗[A] VO ≃ₗ[A] Va ⊗[A] Vb)
    (hι : ι (τab 1 ⊗ₜ τO 1) = τa 1 ⊗ₜ τb 1) :
    cubeNorm A hA hab hO ha hb τab τO τa τb ι =
      TensorProduct.congr
        (extEquiv v ((τab.symm.trans τa).restrictScalars R))
        (extEquiv v ((τO.symm.trans τb).restrictScalars R)) := by
  have hN : ∀ {V : Type u} [AddCommGroup V] [Module A V] [Module R V] [IsScalarTower R A V]
      (τ : A ≃ₗ[A] V) (x : ⋀[R]^v V),
      normOf R A v (τ 1) (exteriorPower.map v (τ.symm.restrictScalars R).toLinearMap x) = x := by
    intro V _ _ _ _ τ x
    rw [normOf, ← LinearMap.comp_apply, ← exteriorPower.map_comp]
    have : mulRight R A (τ 1) ∘ₗ (τ.symm.restrictScalars R).toLinearMap = LinearMap.id := by
      ext y; simp [← map_smul]
    rw [this, exteriorPower.map_id, LinearMap.id_apply]
  have hN' : ∀ {V V' : Type u} [AddCommGroup V] [Module A V] [Module R V] [IsScalarTower R A V]
      [AddCommGroup V'] [Module A V'] [Module R V'] [IsScalarTower R A V']
      (τ : A ≃ₗ[A] V) (τ' : A ≃ₗ[A] V') (α : ⋀[R]^v A),
      exteriorPower.map v ((τ.symm.trans τ').restrictScalars R).toLinearMap
        (normOf R A v (τ 1) α) = normOf R A v (τ' 1) α := by
    intro V V' _ _ _ _ _ _ _ _ τ τ' α
    rw [normOf, normOf, ← LinearMap.comp_apply, ← exteriorPower.map_comp]
    congr 2
    ext y; simp [← map_smul]
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext' fun x y => ?_
  rw [← hN τab x, ← hN τO y]
  set α := exteriorPower.map v (τab.symm.restrictScalars R).toLinearMap x
  set β := exteriorPower.map v (τO.symm.restrictScalars R).toLinearMap y
  simp only [LinearEquiv.coe_coe, cubeNorm, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    detNorm_normOf, TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.refl_apply,
    normTensor_normOf, normCongr_normOf, hι, extEquiv_apply, hN']
  rw [← normTensor_normOf hA τa τb, LinearEquiv.symm_apply_apply,
    TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.symm_apply_eq]
  simp only [TensorProduct.congr_tmul, detNorm_normOf]

end CubeFrames


section FrameIndep

variable {R : Type u} [CommRing R] [Nontrivial R] (A : Type u) [CommRing A] [Algebra R A] {v : ℕ}
  (hA : HasRank (R := R) A v) [Module.Finite R A] [Module.Projective R A]
  {Vab VO Va Vb : Type u} [AddCommGroup Vab] [Module A Vab] [Module R Vab]
  [IsScalarTower R A Vab] [AddCommGroup VO] [Module A VO] [Module R VO] [IsScalarTower R A VO]
  [AddCommGroup Va] [Module A Va] [Module R Va] [IsScalarTower R A Va] [AddCommGroup Vb]
  [Module A Vb] [Module R Vb] [IsScalarTower R A Vb]
  [Module.Finite R Vab] [Module.Projective R Vab] [Module.Finite R VO] [Module.Projective R VO]
  [Module.Finite R Va] [Module.Projective R Va] [Module.Finite R Vb] [Module.Projective R Vb]
  (hab : HasRank (R := R) Vab v) (hO : HasRank (R := R) VO v) (ha : HasRank (R := R) Va v)
  (hb : HasRank (R := R) Vb v)

/-- `cubeNorm` does not depend on the frames (D3's `normTensor_indep`). -/
theorem cubeNorm_indep (τab σab : A ≃ₗ[A] Vab) (τO σO : A ≃ₗ[A] VO) (τa σa : A ≃ₗ[A] Va)
    (τb σb : A ≃ₗ[A] Vb) (ι : Vab ⊗[A] VO ≃ₗ[A] Va ⊗[A] Vb) :
    cubeNorm A hA hab hO ha hb τab τO τa τb ι = cubeNorm A hA hab hO ha hb σab σO σa σb ι := by
  unfold cubeNorm
  rw [normTensor_indep hA τab σab τO σO, normTensor_indep hA τa σa τb σb]

include hA hab hO ha hb in
/-- **Frame independence of the restriction isomorphism**: the frame transports for two frame
families, each compatible with the multiplication `ι`, coincide. (Changing the trivializations
near the divisor by units compatibly with multiplication does not change it.) -/
theorem frames_indep (τab σab : A ≃ₗ[A] Vab) (τO σO : A ≃ₗ[A] VO) (τa σa : A ≃ₗ[A] Va)
    (τb σb : A ≃ₗ[A] Vb) (ι : Vab ⊗[A] VO ≃ₗ[A] Va ⊗[A] Vb)
    (hτ : ι (τab 1 ⊗ₜ τO 1) = τa 1 ⊗ₜ τb 1) (hσ : ι (σab 1 ⊗ₜ σO 1) = σa 1 ⊗ₜ σb 1) :
    TensorProduct.congr (extEquiv v ((τab.symm.trans τa).restrictScalars R))
        (extEquiv v ((τO.symm.trans τb).restrictScalars R)) =
      TensorProduct.congr (extEquiv v ((σab.symm.trans σa).restrictScalars R))
        (extEquiv v ((σO.symm.trans σb).restrictScalars R)) := by
  rw [← cubeNorm_eq_frames A hA hab hO ha hb _ _ _ _ ι hτ,
    ← cubeNorm_eq_frames A hA hab hO ha hb _ _ _ _ ι hσ, cubeNorm_indep]

end FrameIndep

section Transport

variable {R : Type u} [CommRing R] [Nontrivial R] (A : Type u) [CommRing A] [Algebra R A] {v : ℕ}
  (hA : HasRank (R := R) A v) [Module.Finite R A] [Module.Projective R A]
  {Wab WO Wa Wb : Type u} [AddCommGroup Wab] [Module R Wab] [AddCommGroup WO] [Module R WO]
  [AddCommGroup Wa] [Module R Wa] [AddCommGroup Wb] [Module R Wb]
  [Module.Finite R Wab] [Module.Projective R Wab] [Module.Finite R WO] [Module.Projective R WO]
  [Module.Finite R Wa] [Module.Projective R Wa] [Module.Finite R Wb] [Module.Projective R Wb]

include hA in
/-- **A frame-built restriction isomorphism is the norm cube.** If `W_x ≅ A` (`R`-linearly, e.g.
`Γ(D, L_x|_D) ≅ 𝒪_D` by chart frames), then `⋀(f_a⁻¹ f_{ab}) ⊗ ⋀(f_b⁻¹ f_𝒪)` is the conjugate of
D3b-2's `cubeNorm` for the `𝒪_D`-modules `A` with the multiplication `A ⊗_A A = A ⊗_A A`. -/
theorem transport_eq_cubeNorm (fab : Wab ≃ₗ[R] A) (fO : WO ≃ₗ[R] A) (fa : Wa ≃ₗ[R] A)
    (fb : Wb ≃ₗ[R] A) :
    TensorProduct.congr (extEquiv v (fab.trans fa.symm)) (extEquiv v (fO.trans fb.symm)) =
      (TensorProduct.congr (extEquiv v fab) (extEquiv v fO)).trans
        ((cubeNorm A hA hA hA hA hA (LinearEquiv.refl A A) (LinearEquiv.refl A A)
          (LinearEquiv.refl A A) (LinearEquiv.refl A A) (LinearEquiv.refl A (A ⊗[A] A))).trans
          (TensorProduct.congr (extEquiv v fa) (extEquiv v fb)).symm) := by
  rw [cubeNorm_eq_frames A hA hA hA hA hA _ _ _ _ _ rfl]
  have hr : ∀ z : ⋀[R]^v A, exteriorPower.map v
      (((LinearEquiv.refl A A).symm.trans (LinearEquiv.refl A A)).restrictScalars R).toLinearMap z
        = z := fun z => by
    rw [show (((LinearEquiv.refl A A).symm.trans (LinearEquiv.refl A A)).restrictScalars R
      ).toLinearMap = LinearMap.id from rfl, exteriorPower.map_id, LinearMap.id_apply]
  have ht : ∀ {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
      [AddCommGroup Z] [Module R Z] (e : X ≃ₗ[R] Y) (f : Y ≃ₗ[R] Z) (z : ⋀[R]^v X),
      exteriorPower.map v (e.trans f).toLinearMap z =
        exteriorPower.map v f.toLinearMap (exteriorPower.map v e.toLinearMap z) := by
    intro X Y Z _ _ _ _ _ _ e f z
    rw [LinearEquiv.coe_trans, exteriorPower.map_comp, LinearMap.comp_apply]
  have hs : ∀ {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
      [Module.Finite R X] [Module.Projective R X] [Module.Finite R Y] [Module.Projective R Y]
      (e : X ≃ₗ[R] Y) (z : ⋀[R]^v Y),
      (extEquiv v e).symm z = exteriorPower.map v e.symm.toLinearMap z := fun _ _ => rfl
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.congr_symm_tmul, extEquiv_apply, hr, hs, ht]

end Transport


/-! ### The restriction isomorphisms of `biaddOfSection` are norm cubes -/

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

/-- **`mD` of `biaddOfSection` is the norm cube on `𝒪_D = A₀/s₀`**, conjugated by the chart-frame
identifications `Γ(D, L_x|_D) ≅ 𝒪_D` (`sV`). -/
theorem mD_eq_cubeNorm (a b w : C.A01ˣ) {s0 : C.A0} {c : C.A1}
    (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) {d : ℕ}
    [Module.Finite R (C.A0 ⧸ Ideal.span {s0})] [Module.Projective R (C.A0 ⧸ Ideal.span {s0})]
    (hA : HasRank (R := R) (C.A0 ⧸ Ideal.span {s0}) d)
    (hab : (↑(a * b * w) : C.A01) = ↑(a * b) * ↑w) (hO : (↑w : C.A01) = ↑(1 : C.A01ˣ) * ↑w)
    (ha : (↑(a * w) : C.A01) = ↑a * ↑w) (hb : (↑(b * w) : C.A01) = ↑b * ↑w) :
    TensorProduct.congr (extEquiv d (C.sSwap (a * b) (a * b * w) a (a * w) w hs hab ha))
        (extEquiv d (C.sSwap 1 w b (b * w) w hs hO hb)) =
      (TensorProduct.congr (extEquiv d (C.sV (a * b) (a * b * w) w hs hab))
          (extEquiv d (C.sV 1 w w hs hO))).trans
        ((cubeNorm _ hA hA hA hA hA (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
          (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)).trans
          (TensorProduct.congr (extEquiv d (C.sV a (a * w) w hs ha))
            (extEquiv d (C.sV b (b * w) w hs hb))).symm) :=
  transport_eq_cubeNorm _ hA _ _ _ _

/-- **`mE` of `biaddOfSection` is the norm cube on `𝒪_{nE} = A₁/yⁿ`**, conjugated by the
chart-frame identifications `Γ(nE, L_x|_{nE}) ≅ 𝒪_{nE}` (`eV`). -/
theorem mE_eq_cubeNorm (u v u' v' u'' v'' u''' v''' : C.A01ˣ) (n : ℕ) {e : ℕ}
    [Module.Finite R (C.A1 ⧸ Ideal.span {C.y1 ^ n})]
    [Module.Projective R (C.A1 ⧸ Ideal.span {C.y1 ^ n})]
    (hA : HasRank (R := R) (C.A1 ⧸ Ideal.span {C.y1 ^ n}) e)
    (h1 : (v : C.A01) = u * ↑(C.xU ^ n)) (h2 : (v' : C.A01) = u' * ↑(C.xU ^ n))
    (h3 : (v'' : C.A01) = u'' * ↑(C.xU ^ n)) (h4 : (v''' : C.A01) = u''' * ↑(C.xU ^ n)) :
    TensorProduct.congr (extEquiv e (C.eSwap u v u'' v'' n h1 h3))
        (extEquiv e (C.eSwap u' v' u''' v''' n h2 h4)) =
      (TensorProduct.congr (extEquiv e (C.eV u v n h1)) (extEquiv e (C.eV u' v' n h2))).trans
        ((cubeNorm _ hA hA hA hA hA (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
          (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)).trans
          (TensorProduct.congr (extEquiv e (C.eV u'' v'' n h3))
            (extEquiv e (C.eV u''' v''' n h4))).symm) :=
  transport_eq_cubeNorm _ hA _ _ _ _

end P1Cover

end ArithCoh.Deligne
