module
public import RequestProject.Parshin.PrymMixed.Raw
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymMixed
open PrymPair PrymBoundary
variable {R : Type*} [CommRing R]

def evaluationIdeal (a : Fin 8 → R) (x : R) : Ideal R :=
  Ideal.span (Set.range (fun z : PairIndex => (x-a z.val.1)*(x-a z.val.2)))

theorem raw_evaluation_mem (a : Fin 8 → R) (x : R) (v : Six R) (hv : v ∈ rawImage a) :
    evaluate x v ∈ evaluationIdeal a x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨z,rfl⟩ | hv
    · rw [q_evaluation]
      exact (evaluationIdeal a x).mul_mem_right _ (Ideal.subset_span (Set.mem_range.mpr ⟨z.1,rfl⟩))
    · obtain rfl := Set.mem_singleton_iff.mp hv
      simp [evaluate,oddColumn]
  | zero => simp [evaluate]
  | add v w hv hw ihv ihw =>
    change evalLinear x (v+w) ∈ _
    rw [map_add]
    exact (evaluationIdeal a x).add_mem ihv ihw
  | smul c v hv ih =>
    change evalLinear x (c • v) ∈ _
    rw [map_smul]
    exact (evaluationIdeal a x).smul_mem c ih

/-- Explicit degree-one coordinate isolation, with a unit difference. -/
theorem isolated_evaluation_lift (a : Fin 8 → R) (x y : R) (hxy : IsUnit (x-y))
    (z : R) (hz : z ∈ evaluationIdeal a x) :
    ∃ v : Six R, v ∈ rawImage a ∧ evaluate x v=z ∧ evaluate y v=0 := by
  obtain ⟨U,hU⟩ := hxy
  have hcancel : (↑U⁻¹ : R)*(x-y)=1 := by rw [←hU]; simp
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ij,rfl⟩ := hz
    let v := (↑U⁻¹ : R) • (qColumn (a ij.val.1) (a ij.val.2) 1 -
      y • qColumn (a ij.val.1) (a ij.val.2) 0)
    have hmem : v ∈ rawImage a := (rawImage a).smul_mem _ ((rawImage a).sub_mem
      (q_mem a _ _ (ne_of_lt ij.property) 1)
      ((rawImage a).smul_mem _ (q_mem a _ _ (ne_of_lt ij.property) 0)))
    refine ⟨v,hmem,?_,?_⟩
    · change evalLinear x v=_
      simp only [v,map_smul,map_sub,smul_eq_mul]
      change (↑U⁻¹ : R)*(evaluate x (qColumn (a ij.val.1) (a ij.val.2) 1)-
        y*evaluate x (qColumn (a ij.val.1) (a ij.val.2) 0))=_
      rw [q_evaluation,q_evaluation]
      norm_num only [Fin.val_one,Fin.val_zero,pow_one,pow_zero]
      linear_combination ((x-a ij.val.1)*(x-a ij.val.2))*hcancel
    · change evalLinear y v=0
      simp only [v,map_smul,map_sub,smul_eq_mul]
      change (↑U⁻¹ : R)*(evaluate y (qColumn (a ij.val.1) (a ij.val.2) 1)-
        y*evaluate y (qColumn (a ij.val.1) (a ij.val.2) 0))=0
      rw [q_evaluation,q_evaluation]
      norm_num only [Fin.val_one,Fin.val_zero,pow_one,pow_zero]
      ring
  | zero => exact ⟨0,(rawImage a).zero_mem,by simp [evaluate],by simp [evaluate]⟩
  | add z w hz hw ihz ihw =>
    obtain ⟨v,hv,hvx,hvy⟩ := ihz
    obtain ⟨u,hu,hux,huy⟩ := ihw
    refine ⟨v+u,(rawImage a).add_mem hv hu,?_,?_⟩
    · change evalLinear x (v+u)=z+w
      rw [map_add]; exact congrArg₂ (·+·) hvx hux
    · change evalLinear y (v+u)=0
      rw [map_add]; change evaluate y v+evaluate y u=0; rw [hvy,huy,add_zero]
  | smul c z hz ih =>
    obtain ⟨v,hv,hvx,hvy⟩ := ih
    refine ⟨c • v,(rawImage a).smul_mem c hv,?_,?_⟩
    · change evalLinear x (c • v)=c • z
      rw [map_smul]; exact congrArg (c • ·) hvx
    · change evalLinear y (c • v)=0
      rw [map_smul]; change c • evaluate y v=0; rw [hvy,smul_zero]

/-- Monic division realized in coefficient coordinates, including the odd
coordinate. The anchor block is already in the full raw image. -/
theorem anchor_kernel_mem (a : Fin 8 → R) (r s : Fin 8) (hrs : r ≠ s)
    (hab : IsUnit (a s-a r)) (v : Six R)
    (hr : evaluate (a r) v=0) (hs : evaluate (a s) v=0) : v ∈ rawImage a := by
  obtain ⟨p,hp⟩ := q_preimage (a r) (a s) 0 0 v hab hr hs
  have he : (jointMatrix (a r) (a s) 0 0).mulVec p=
      p 0 • qColumn (a r) (a s) 0 + p 1 • qColumn (a r) (a s) 1 +
        p 2 • qColumn (a r) (a s) 2 + p 5 • oddColumn := by
    ext i; fin_cases i <;> simp [jointMatrix,qColumn,oddColumn,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ] <;> ring
  rw [←hp,he]
  exact (rawImage a).add_mem ((rawImage a).add_mem ((rawImage a).add_mem
    ((rawImage a).smul_mem _ (q_mem a r s hrs 0))
    ((rawImage a).smul_mem _ (q_mem a r s hrs 1)))
    ((rawImage a).smul_mem _ (q_mem a r s hrs 2))) ((rawImage a).smul_mem _ (odd_mem a))

theorem raw_image_iff (a : Fin 8 → R) (r s : Fin 8) (hrs : r ≠ s)
    (hab : IsUnit (a s-a r)) (v : Six R) :
    v ∈ rawImage a ↔ evaluate (a r) v ∈ evaluationIdeal a (a r) ∧
      evaluate (a s) v ∈ evaluationIdeal a (a s) := by
  constructor
  · intro hv; exact ⟨raw_evaluation_mem a _ _ hv,raw_evaluation_mem a _ _ hv⟩
  · rintro ⟨hr,hs⟩
    obtain ⟨u,hu,hur,hus⟩ := isolated_evaluation_lift a (a r) (a s)
      (by convert hab.neg using 1 <;> ring) _ hr
    obtain ⟨w,hw,hws,hwr⟩ := isolated_evaluation_lift a (a s) (a r) hab _ hs
    have hnr : evaluate (a r) (v-u-w)=0 := by
      change evalLinear (a r) (v-u-w)=0
      rw [map_sub,map_sub]; change evaluate (a r) v-evaluate (a r) u-evaluate (a r) w=0
      rw [hur,hwr]; ring
    have hns : evaluate (a s) (v-u-w)=0 := by
      change evalLinear (a s) (v-u-w)=0
      rw [map_sub,map_sub]; change evaluate (a s) v-evaluate (a s) u-evaluate (a s) w=0
      rw [hus,hws]; ring
    have hn := anchor_kernel_mem a r s hrs hab (v-u-w) hnr hns
    have hh := (rawImage a).add_mem ((rawImage a).add_mem hn hu) hw
    have he : v-u-w+u+w=v := by abel
    rwa [he] at hh

def crtFunctional (a : Fin 8 → R) (r s : Fin 8) : Six R →ₗ[R]
    (R ⧸ evaluationIdeal a (a r)) × (R ⧸ evaluationIdeal a (a s)) :=
  (((evaluationIdeal a (a r)).mkQ).comp (evalLinear (a r))).prod
    (((evaluationIdeal a (a s)).mkQ).comp (evalLinear (a s)))

theorem crt_surjective (a : Fin 8 → R) (r s : Fin 8) (hab : IsUnit (a s-a r)) :
    Function.Surjective (crtFunctional a r s) := by
  rintro ⟨z,w⟩
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨U,hU⟩ := hab
  have hc : (↑U⁻¹ : R)*(a s-a r)=1 := by rw [←hU]; simp
  let d := (↑U⁻¹ : R)*(q-p)
  let v : Six R := ![p-a r*d,d,0,0,0,0]
  have hr : evaluate (a r) v=p := by simp [evaluate,v]; ring
  have hs : evaluate (a s) v=q := by
    simp [evaluate,v,d]
    linear_combination (q-p)*hc
  refine ⟨v,?_⟩
  apply Prod.ext <;> change Ideal.Quotient.mk _ (evaluate _ v)=_
  · rw [hr]
  · rw [hs]

theorem raw_image_kernel (a : Fin 8 → R) (r s : Fin 8) (hrs : r ≠ s)
    (hab : IsUnit (a s-a r)) : rawImage a=LinearMap.ker (crtFunctional a r s) := by
  ext v
  rw [raw_image_iff a r s hrs hab,LinearMap.mem_ker]
  change _ ↔ (Ideal.Quotient.mk _ (evaluate (a r) v),Ideal.Quotient.mk _ (evaluate (a s) v))=0
  simp only [Prod.mk_eq_zero,Ideal.Quotient.eq_zero_iff_mem]

/-- Exact full-packet cokernel: no assumed cokernel or rank conclusion. -/
def rawCokernelEquiv (a : Fin 8 → R) (r s : Fin 8) (hrs : r ≠ s)
    (hab : IsUnit (a s-a r)) :
    (Six R ⧸ LinearMap.range (fullPacket a).mulVecLin) ≃ₗ[R]
      (R ⧸ evaluationIdeal a (a r)) × (R ⧸ evaluationIdeal a (a s)) :=
  (Submodule.quotEquivOfEq _ _ ((full_image_compression a).trans (raw_image_kernel a r s hrs hab))).trans
    ((crtFunctional a r s).quotKerEquivOfSurjective (crt_surjective a r s hab))
end ArithCoh.Parshin.PrymMixed
