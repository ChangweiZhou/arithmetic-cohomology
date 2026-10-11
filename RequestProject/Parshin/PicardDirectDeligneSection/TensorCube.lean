import RequestProject.Parshin.PicardCanonicalPetri.ChartProducer

/-! Actual tensor-cube map and section. Global determinant/Deligne sheaf
realization is not asserted by these module-level constructions. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Parshin.PicardDirectDeligneSection
open PicardCanonicalPetri
variable {R M K : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K]

abbrev Cube (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :=
  M ⊗[R] (M ⊗[R] M)

def cubeMap (j : M →ₗ[R] K) : Cube R M →ₗ[R] Cube R K :=
  TensorProduct.map j (TensorProduct.map j j)

def cubeFrame (e : M ≃ₗ[R] R) : Cube R M ≃ₗ[R] R :=
  (TensorProduct.congr e ((TensorProduct.congr e e).trans (TensorProduct.lid R R))).trans
    (TensorProduct.lid R R)

lemma cubeFrame_tmul (e : M ≃ₗ[R] R) (x y z : M) :
    cubeFrame e (x ⊗ₜ[R] (y ⊗ₜ[R] z))=e x*e y*e z := by
  simp [cubeFrame,mul_assoc]

/-- Tensoring a supplied line map three times multiplies its coefficient
three times, proved on the actual tensor carrier. -/
theorem cubeMap_coefficient (e : M ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : M →ₗ[R] K) (c : R) (hj : ∀ x,f (j x)=c*e x) (sigma : Cube R M) :
    cubeFrame f (cubeMap j sigma)=c^3*cubeFrame e sigma := by
  induction sigma using TensorProduct.induction_on with
  | zero => simp [cubeMap]
  | add x y hx hy => simp only [map_add,hx,hy,mul_add]
  | tmul x v =>
    induction v using TensorProduct.induction_on with
    | zero => simp [cubeMap]
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz,mul_add]
    | tmul y z =>
      simp only [cubeMap,TensorProduct.map_tmul,cubeFrame_tmul,hj]
      ring

def directSection (j : M →ₗ[R] K) (sigma : Cube R M) : Cube R K := cubeMap j sigma

/-- Local integral section in the actual cube of the source line. -/
def localSigma (e : M ≃ₗ[R] R) (u : Rˣ) (s : R) : Cube R M :=
  (cubeFrame e).symm ((u:R)*s^3)

theorem direct_section_coefficient (e : M ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : M →ₗ[R] K) (v u : Rˣ) (s : R)
    (hj : ∀ x,f (j x)=(v:R)*s^2*e x) :
    cubeFrame f (directSection j (localSigma e u s))=(v:R)^3*(u:R)*s^9 := by
  rw [directSection,cubeMap_coefficient e f j _ hj]
  simp only [localSigma,LinearEquiv.apply_symm_apply]
  ring

/-- Instantiation with the independently constructed, frame-independent
Petri cancellation map; its s^2 coefficient is proved upstream. -/
theorem chart_direct_section (e : M ≃ₗ[R] R)
    {L F : Type*} [AddCommGroup L] [Module R L] [AddCommGroup F] [Module R F]
    (l : L ≃ₗ[R] R) (f : F ≃ₗ[R] R) (u : Rˣ) (s : R) :
    cubeFrame (LinearEquiv.refl R R)
      (directSection (cancelMap l (chartDeterminant e l f s) (pairingFrame f l))
        (localSigma e u s))=(u:R)*s^9 := by
  have hj (x : M) : (LinearEquiv.refl R R)
      (cancelMap l (chartDeterminant e l f s) (pairingFrame f l) x)=
        ((1:Rˣ):R)*s^2*e x := by simpa using chart_cancel_coefficient e l f s x
  simpa using direct_section_coefficient e (LinearEquiv.refl R R)
    (cancelMap l (chartDeterminant e l f s) (pairingFrame f l)) 1 u s hj

end ArithCoh.Parshin.PicardDirectDeligneSection
