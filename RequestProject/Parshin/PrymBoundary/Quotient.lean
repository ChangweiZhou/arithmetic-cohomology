module
public import RequestProject.Parshin.PrymBoundary.Supports
public import Mathlib.LinearAlgebra.Isomorphisms
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
variable {R : Type*} [CommRing R]
abbrev Six (R : Type*) := Fin 6 → R

def evaluate (x : R) (h : Six R) := h 0+h 1*x+h 2*x^2+h 3*x^3+h 4*x^4

def evalLinear (x : R) : Six R →ₗ[R] R where
  toFun := evaluate x
  map_add' h k := by simp [evaluate]; ring
  map_smul' c h := by simp [evaluate]; ring

def rem₀ (a b : R) (h : Six R) := h 0-a*b*h 2-a*b*(a+b)*h 3-a*b*((a+b)^2-a*b)*h 4
def rem₁ (a b : R) (h : Six R) := h 1+(a+b)*h 2+((a+b)^2-a*b)*h 3+((a+b)^3-2*a*b*(a+b))*h 4

theorem evaluation_remainders (a b : R) (h : Six R) :
    evaluate a h=rem₀ a b h+a*rem₁ a b h ∧
    evaluate b h=rem₀ a b h+b*rem₁ a b h := by
  unfold evaluate rem₀ rem₁
  constructor <;> ring

theorem q_preimage (a b : R) (F G : Fin 5 → R) (h : Six R)
    (hab : IsUnit (b-a)) (ha : evaluate a h=0) (hb : evaluate b h=0) :
    ∃ p : Six R, (jointMatrix a b F G).mulVec p=h := by
  obtain ⟨u,hu⟩ := hab
  have hr1 : rem₁ a b h=0 := by
    have he : (b-a)*rem₁ a b h=0 := by
      obtain ⟨ea,eb⟩ := evaluation_remainders a b h
      linear_combination ea-eb+hb-ha
    rw [←hu] at he
    exact u.isUnit.mul_right_eq_zero.mp he
  have hr0 : rem₀ a b h=0 := by
    have he := (evaluation_remainders a b h).1
    rw [ha,hr1,mul_zero,add_zero] at he
    exact he.symm
  dsimp [rem₀] at hr0
  dsimp [rem₁] at hr1
  refine ⟨![h 2+(a+b)*h 3+((a+b)^2-a*b)*h 4,h 3+(a+b)*h 4,h 4,0,0,h 5],?_⟩
  ext i
  fin_cases i <;> simp [jointMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · linear_combination -hr0
  · linear_combination -hr1
  · ring
  · ring

theorem evaluation_image (a b : R) (F G : Fin 5 → R) (v : Six R) :
    evaluate a ((jointMatrix a b F G).mulVec v)=
      (F 0+F 1*a+F 2*a^2+F 3*a^3+F 4*a^4)*v 3+
      (G 0+G 1*a+G 2*a^2+G 3*a^3+G 4*a^4)*v 4 ∧
    evaluate b ((jointMatrix a b F G).mulVec v)=
      (F 0+F 1*b+F 2*b^2+F 3*b^3+F 4*b^4)*v 3+
      (G 0+G 1*b+G 2*b^2+G 3*b^3+G 4*b^4)*v 4 := by
  constructor <;> simp [evaluate,jointMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

def extended (F : Fin 5 → R) : Six R := ![F 0,F 1,F 2,F 3,F 4,0]

/-- A constructive integral image calculation. The residual divisibility,
not the desired cokernel, is an input. No field division is used. -/
theorem image_iff_divisible (a b t u v : R) (F G : Fin 5 → R)
    (hab : IsUnit (b-a)) (hu : IsUnit u) (hv : IsUnit v)
    (hFa : evaluate a (extended F)=0) (hFb : evaluate b (extended F)=t*u)
    (hGa : evaluate a (extended G)=v) (hGb : evaluate b (extended G)=0)
    (h : Six R) :
    (∃ p, (jointMatrix a b F G).mulVec p=h) ↔ t ∣ evaluate b h := by
  constructor
  · rintro ⟨p,rfl⟩
    have he := (evaluation_image a b F G p).2
    change evaluate b _=evaluate b (extended F)*p 3+evaluate b (extended G)*p 4 at he
    rw [hFb,hGb,zero_mul,add_zero] at he
    exact ⟨u*p 3,by rw [he]; ring⟩
  · rintro ⟨z,hz⟩
    obtain ⟨U,hU⟩ := hu
    obtain ⟨V,hV⟩ := hv
    let A : R := (↑U⁻¹ : R)*z
    let B : R := (↑V⁻¹ : R)*evaluate a h
    let n : Six R := h-A • extended F-B • extended G
    have hAu : A*u=z := by rw [←hU]; dsimp [A]; simp [mul_assoc,mul_left_comm]
    have hBv : B*v=evaluate a h := by
      rw [←hV]
      dsimp [B]
      calc _=((↑V⁻¹:R)*(↑V:R))*evaluate a h := by ring
           _=evaluate a h := by simp
    have hnA : evaluate a n=0 := by
      change evalLinear a (h-A • extended F-B • extended G)=0
      rw [map_sub,map_sub,map_smul,map_smul]
      change evaluate a h-A*evaluate a (extended F)-B*evaluate a (extended G)=0
      rw [hFa,hGa,hBv]; ring
    have hnB : evaluate b n=0 := by
      change evalLinear b (h-A • extended F-B • extended G)=0
      rw [map_sub,map_sub,map_smul,map_smul]
      change evaluate b h-A*evaluate b (extended F)-B*evaluate b (extended G)=0
      rw [hFb,hGb,hz]
      linear_combination -t*hAu
    obtain ⟨p,hp⟩ := q_preimage a b F G n hab hnA hnB
    refine ⟨p+![0,0,0,A,B,0],?_⟩
    rw [Matrix.mulVec_add,hp]
    ext i
    fin_cases i <;> simp [n,extended,jointMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

def nodeFunctional (b t : R) : Six R →ₗ[R] R ⧸ Ideal.span {t} :=
  (Ideal.span {t}).mkQ.comp (evalLinear b)

theorem nodeFunctional_surjective (b t : R) : Function.Surjective (nodeFunctional b t) := by
  intro z
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨![r,0,0,0,0,0],?_⟩
  simp [nodeFunctional,evalLinear,evaluate]

theorem image_eq_kernel (a b t u v : R) (F G : Fin 5 → R)
    (hab : IsUnit (b-a)) (hu : IsUnit u) (hv : IsUnit v)
    (hFa : evaluate a (extended F)=0) (hFb : evaluate b (extended F)=t*u)
    (hGa : evaluate a (extended G)=v) (hGb : evaluate b (extended G)=0) :
    LinearMap.range (jointMatrix a b F G).mulVecLin=LinearMap.ker (nodeFunctional b t) := by
  ext h
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  change (∃ p, (jointMatrix a b F G).mulVec p=h) ↔
    (Ideal.Quotient.mk (Ideal.span {t})) (evaluate b h)=0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact image_iff_divisible a b t u v F G hab hu hv hFa hFb hGa hGb h

def cyclicCokernelEquiv (a b t u v : R) (F G : Fin 5 → R)
    (hab : IsUnit (b-a)) (hu : IsUnit u) (hv : IsUnit v)
    (hFa : evaluate a (extended F)=0) (hFb : evaluate b (extended F)=t*u)
    (hGa : evaluate a (extended G)=v) (hGb : evaluate b (extended G)=0) :
    (Six R ⧸ LinearMap.range (jointMatrix a b F G).mulVecLin) ≃ₗ[R] R ⧸ Ideal.span {t} :=
  (Submodule.quotEquivOfEq _ _ (image_eq_kernel a b t u v F G hab hu hv hFa hFb hGa hGb)).trans
    ((nodeFunctional b t).quotKerEquivOfSurjective (nodeFunctional_surjective b t))
end ArithCoh.Parshin.PrymBoundary
