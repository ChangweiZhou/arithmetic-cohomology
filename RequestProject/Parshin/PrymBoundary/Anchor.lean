module
public import RequestProject.Parshin.PrymBoundary.Quotient
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
variable {R : Type*} [CommRing R]

theorem q_preimage_remainders (a b : R) (F G : Fin 5 → R) (h : Six R)
    (h0 : rem₀ a b h=0) (h1 : rem₁ a b h=0) :
    ∃ p : Six R, (jointMatrix a b F G).mulVec p=h := by
  dsimp [rem₀] at h0
  dsimp [rem₁] at h1
  refine ⟨![h 2+(a+b)*h 3+((a+b)^2-a*b)*h 4,h 3+(a+b)*h 4,h 4,0,0,h 5],?_⟩
  ext i
  fin_cases i <;> simp [jointMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · linear_combination -h0
  · linear_combination -h1
  · ring
  · ring

/-- The anchor--anchor collision does not require a unit anchor difference.
The two unit linear remainders supply the cyclic quotient instead. -/
theorem anchor_image_iff (a b : R) (F G : Fin 5 → R)
    (hFa : evaluate a (extended F)=0) (hGb : evaluate b (extended G)=0)
    (hu : IsUnit (rem₁ a b (extended F))) (hv : IsUnit (rem₁ a b (extended G)))
    (h : Six R) :
    (∃ p, (jointMatrix a b F G).mulVec p=h) ↔ (a-b) ∣ evaluate a h := by
  have hGa : evaluate a (extended G)=(a-b)*rem₁ a b (extended G) := by
    obtain ⟨ea,eb⟩ := evaluation_remainders a b (extended G)
    linear_combination ea-eb+hGb
  constructor
  · rintro ⟨p,rfl⟩
    have he := (evaluation_image a b F G p).1
    change evaluate a _=evaluate a (extended F)*p 3+evaluate a (extended G)*p 4 at he
    rw [hFa,hGa,zero_mul,zero_add] at he
    exact ⟨rem₁ a b (extended G)*p 4,by rw [he]; ring⟩
  · rintro ⟨z,hz⟩
    obtain ⟨U,hU⟩ := hu
    obtain ⟨V,hV⟩ := hv
    let A : R := (↑U⁻¹:R)*(rem₁ a b h-z)
    let B : R := (↑V⁻¹:R)*z
    have hAu : A*rem₁ a b (extended F)=rem₁ a b h-z := by
      rw [←hU]; dsimp [A]
      calc _=((↑U⁻¹:R)*(↑U:R))*(rem₁ a b h-z) := by ring
           _=rem₁ a b h-z := by simp
    have hBv : B*rem₁ a b (extended G)=z := by
      rw [←hV]; dsimp [B]
      calc _=((↑V⁻¹:R)*(↑V:R))*z := by ring
           _=z := by simp
    let n : Six R := h-A • extended F-B • extended G
    have hn1 : rem₁ a b n=0 := by
      have he : rem₁ a b n=rem₁ a b h-A*rem₁ a b (extended F)-B*rem₁ a b (extended G) := by
        simp [n,rem₁,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,extended,Matrix.vecHead,Matrix.vecTail]
        ring
      rw [he,hAu,hBv]; ring
    have hna : evaluate a n=0 := by
      change evalLinear a (h-A • extended F-B • extended G)=0
      rw [map_sub,map_sub,map_smul,map_smul]
      change evaluate a h-A*evaluate a (extended F)-B*evaluate a (extended G)=0
      rw [hFa,hGa,hz]
      linear_combination -(a-b)*hBv
    have hn0 : rem₀ a b n=0 := by
      have he := (evaluation_remainders a b n).1
      rw [hna,hn1,mul_zero,add_zero] at he
      exact he.symm
    obtain ⟨p,hp⟩ := q_preimage_remainders a b F G n hn0 hn1
    refine ⟨p+![0,0,0,A,B,0],?_⟩
    rw [Matrix.mulVec_add,hp]
    ext i
    fin_cases i <;> simp [n,extended,jointMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem anchor_image_kernel (a b : R) (F G : Fin 5 → R)
    (hFa : evaluate a (extended F)=0) (hGb : evaluate b (extended G)=0)
    (hu : IsUnit (rem₁ a b (extended F))) (hv : IsUnit (rem₁ a b (extended G))) :
    LinearMap.range (jointMatrix a b F G).mulVecLin=LinearMap.ker (nodeFunctional a (a-b)) := by
  ext h
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  change (∃ p, (jointMatrix a b F G).mulVec p=h) ↔
    (Ideal.Quotient.mk (Ideal.span {a-b})) (evaluate a h)=0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact anchor_image_iff a b F G hFa hGb hu hv h

def anchorCokernelEquiv (a b : R) (F G : Fin 5 → R)
    (hFa : evaluate a (extended F)=0) (hGb : evaluate b (extended G)=0)
    (hu : IsUnit (rem₁ a b (extended F))) (hv : IsUnit (rem₁ a b (extended G))) :
    (Six R ⧸ LinearMap.range (jointMatrix a b F G).mulVecLin) ≃ₗ[R] R ⧸ Ideal.span {a-b} :=
  (Submodule.quotEquivOfEq _ _ (anchor_image_kernel a b F G hFa hGb hu hv)).trans
    ((nodeFunctional a (a-b)).quotKerEquivOfSurjective (nodeFunctional_surjective a (a-b)))

theorem quartic_linear_remainder (a b : R) (r : Fin 3 → R) :
    rem₁ a b (extended (quartic a r))=cubic r b := by
  simp [rem₁,extended,quartic,cubic]
  ring
end ArithCoh.Parshin.PrymBoundary
