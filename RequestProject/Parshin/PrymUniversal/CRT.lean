module
public import RequestProject.Parshin.PrymUniversal.Raw
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {R : Type*} [CommRing R] {N : ℕ}

theorem isolated_eval_lift (a : Fin N → R) (n : ℕ) (hn : 1≤n)
    (x y : R) (hxy : IsUnit (x-y)) (z : R) (hz : z ∈ evaluationIdeal a x) :
    ∃ p : R[X], p ∈ rawEven a n ∧ p.eval x=z ∧ p.eval y=0 := by
  obtain ⟨U,hU⟩ := hxy
  have hc : (↑U⁻¹ : R)*(x-y)=1 := by rw [←hU]; simp
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ij,rfl⟩ := hz
    let f := q (a ij.val.1) (a ij.val.2)
    let p := (↑U⁻¹ : R) • (f*X-y • f)
    have h0 : f ∈ rawEven a n := by simpa using raw_q_mem a n _ _ (ne_of_lt ij.property) 0 (by omega)
    have h1 : f*X ∈ rawEven a n := by simpa using raw_q_mem a n _ _ (ne_of_lt ij.property) 1 hn
    refine ⟨p,(rawEven a n).smul_mem _ ((rawEven a n).sub_mem h1 ((rawEven a n).smul_mem _ h0)),?_,?_⟩
    · simp only [p,smul_eq_C_mul,eval_mul,eval_sub,eval_C,eval_X,f,q_eval]
      linear_combination ((x-a ij.val.1)*(x-a ij.val.2))*hc
    · simp [p,smul_eq_C_mul]; ring
  | zero => exact ⟨0,(rawEven a n).zero_mem,by simp,by simp⟩
  | add z w hz hw iz iw =>
    obtain ⟨p,hp,hpx,hpy⟩ := iz
    obtain ⟨h,hh,hhx,hhy⟩ := iw
    exact ⟨p+h,(rawEven a n).add_mem hp hh,by simp [hpx,hhx],by simp [hpy,hhy]⟩
  | smul c z hz ih =>
    obtain ⟨p,hp,hpx,hpy⟩ := ih
    exact ⟨c • p,(rawEven a n).smul_mem c hp,by simp [smul_eq_C_mul,hpx],by simp [smul_eq_C_mul,hpy]⟩

theorem raw_image_iff (a : Fin N → R) (n : ℕ) (hn : 1≤n)
    (r s : Fin N) (hrs : r≠s) (hab : IsUnit (a s-a r))
    (p : R[X]) (hp : p ∈ degreeLT R (n+3)) :
    p ∈ rawEven a n ↔ p.eval (a r) ∈ evaluationIdeal a (a r) ∧
      p.eval (a s) ∈ evaluationIdeal a (a s) := by
  constructor
  · intro h; exact ⟨raw_eval_mem a n _ _ h,raw_eval_mem a n _ _ h⟩
  · rintro ⟨hr,hs⟩
    have hub : IsUnit (a r-a s) := by convert hab.neg using 1 <;> ring
    obtain ⟨u,hu,hur,hus⟩ := isolated_eval_lift a n hn (a r) (a s) hub _ hr
    obtain ⟨v,hv,hvs,hvr⟩ := isolated_eval_lift a n hn (a s) (a r) hab _ hs
    have hz : p-u-v ∈ rawEven a n := raw_anchor_kernel a n r s hrs hab _
      ((degreeLT R (n+3)).sub_mem ((degreeLT R (n+3)).sub_mem hp (rawEven_degree a n hu))
        (rawEven_degree a n hv)) (by simp [hur,hvr]) (by simp [hus,hvs])
    have h := (rawEven a n).add_mem ((rawEven a n).add_mem hz hu) hv
    convert h using 1 <;> abel

def rawSubmodule (a : Fin N → R) (n : ℕ) : Submodule R (degreeLT R (n+3)) :=
  (rawEven a n).comap (degreeLT R (n+3)).subtype

def crtFunctional (a : Fin N → R) (n : ℕ) (r s : Fin N) :
    degreeLT R (n+3) →ₗ[R] (R ⧸ evaluationIdeal a (a r)) × (R ⧸ evaluationIdeal a (a s)) :=
  (((evaluationIdeal a (a r)).mkQ).comp ((leval (a r)).comp (degreeLT R (n+3)).subtype)).prod
    (((evaluationIdeal a (a s)).mkQ).comp ((leval (a s)).comp (degreeLT R (n+3)).subtype))

theorem crt_surjective (a : Fin N → R) (n : ℕ) (r s : Fin N)
    (hab : IsUnit (a s-a r)) : Function.Surjective (crtFunctional a n r s) := by
  rintro ⟨z,w⟩
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨h,rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨U,hU⟩ := hab
  have hc : (↑U⁻¹ : R)*(a s-a r)=1 := by rw [←hU]; simp
  let d := (↑U⁻¹ : R)*(h-p)
  let f := C (p-a r*d)+C d*X
  have hf : f ∈ degreeLT R (n+3) := by
    apply mem_degreeLT.mpr
    apply (degree_add_le _ _).trans_lt
    apply max_lt
    · exact (degree_C_le).trans_lt (by norm_cast; omega)
    · exact (degree_mul_le _ _).trans_lt (by
        apply lt_of_le_of_lt (add_le_add degree_C_le degree_X_le)
        norm_cast; omega)
  have hr : f.eval (a r)=p := by simp [f]; ring
  have hs : f.eval (a s)=h := by simp [f,d]; linear_combination (h-p)*hc
  refine ⟨⟨f,hf⟩,?_⟩
  apply Prod.ext <;> change Ideal.Quotient.mk _ (f.eval _)=_
  · rw [hr]
  · rw [hs]

theorem raw_submodule_kernel (a : Fin N → R) (n : ℕ) (hn : 1≤n)
    (r s : Fin N) (hrs : r≠s) (hab : IsUnit (a s-a r)) :
    rawSubmodule a n=LinearMap.ker (crtFunctional a n r s) := by
  ext p
  change p.val ∈ rawEven a n ↔ crtFunctional a n r s p=0
  rw [raw_image_iff a n hn r s hrs hab p.val p.property]
  change _ ↔ (Ideal.Quotient.mk _ (p.val.eval (a r)),Ideal.Quotient.mk _ (p.val.eval (a s)))=0
  simp only [Prod.mk_eq_zero,Ideal.Quotient.eq_zero_iff_mem]

/-- Constructed cokernel equivalence for every degree cutoff, not an
assumption about the packet index. -/
def rawCokernelEquiv (a : Fin N → R) (n : ℕ) (hn : 1≤n)
    (r s : Fin N) (hrs : r≠s) (hab : IsUnit (a s-a r)) :
    (degreeLT R (n+3) ⧸ rawSubmodule a n) ≃ₗ[R]
      (R ⧸ evaluationIdeal a (a r)) × (R ⧸ evaluationIdeal a (a s)) :=
  (Submodule.quotEquivOfEq _ _ (raw_submodule_kernel a n hn r s hrs hab)).trans
    ((crtFunctional a n r s).quotKerEquivOfSurjective (crt_surjective a n r s hab))

end ArithCoh.Parshin.PrymUniversal
