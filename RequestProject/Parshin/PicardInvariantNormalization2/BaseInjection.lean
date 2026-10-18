import RequestProject.Parshin.PicardInvariantNormalization.CompletedGeneration
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization2
open MvPowerSeries PicardToricIntegration PicardInvariantNormalization
variable {R : Type*} [CommRing R]
def diagonal (k:Fin 3) : CubeResidue := fun _ => k
lemma uv_monomial : (X 0*X 1:BivariateSeries R)=monomial (residueExponent (diagonal 1)) 1 := by
  simpa [diagonal] using (residue_monomial (R:=R) (diagonal 1)).symm

lemma slice_uv_successor (p:BivariateSeries R) (k:Fin 2) :
    cubeSlice (X 0*X 1*p) (diagonal ⟨k.val+1,by omega⟩)=
      cubeSlice p (diagonal ⟨k.val,by omega⟩) := by
  ext d
  rw [uv_monomial]
  change coeff (residueExponent (diagonal ⟨k.val+1,by omega⟩)+3 • d)
      (monomial (residueExponent (diagonal 1)) (1:R)*p)=
    coeff (residueExponent (diagonal ⟨k.val,by omega⟩)+3 • d) p
  rw [coeff_monomial_mul,if_pos,one_mul]
  · apply congrArg (fun e : Fin 2 →₀ ℕ => coeff e p)
    ext i
    simp [residueExponent,diagonal,Finsupp.tsub_apply,Finsupp.smul_apply] <;> omega
  · intro i
    simp [residueExponent,diagonal,Finsupp.smul_apply] <;> omega

lemma slice_uv_zero (p:BivariateSeries R) :
    cubeSlice (X 0*X 1*p) (diagonal 0)=X 0*X 1*cubeSlice p (diagonal 2) := by
  ext d
  rw [uv_monomial]
  change coeff (residueExponent (diagonal 0)+3 • d)
      (monomial (residueExponent (diagonal 1)) (1:R)*p)=
    coeff d (monomial (residueExponent (diagonal 1)) (1:R)*cubeSlice p (diagonal 2))
  rw [coeff_monomial_mul,coeff_monomial_mul]
  have hiff : residueExponent (diagonal 1) ≤ residueExponent (diagonal 0)+3 • d ↔
      residueExponent (diagonal 1) ≤ d := by
    constructor <;> intro h i <;> have hh:=h i
    all_goals simp [residueExponent,diagonal,Finsupp.smul_apply] at hh ⊢
    all_goals omega
  by_cases h : residueExponent (diagonal 1) ≤ d
  · rw [if_pos (hiff.mpr h),if_pos h,one_mul,one_mul]
    change coeff _ p=coeff (residueExponent (diagonal 2)+3 • (d-residueExponent (diagonal 1))) p
    apply congrArg (fun e : Fin 2 →₀ ℕ => coeff e p)
    ext i
    have hh:=h i
    simp [residueExponent,diagonal,Finsupp.tsub_apply,Finsupp.smul_apply] at hh ⊢
    omega
  · rw [if_neg (fun hh=>h (hiff.mp hh)),if_neg h]

lemma slice_expand_zero (p:BivariateSeries R) :
    cubeSlice (expand 3 (by decide) p) (diagonal 0)=p := by
  ext d
  change coeff (residueExponent (diagonal 0)+3 • d) (expand 3 (by decide) p)=coeff d p
  have hz : residueExponent (diagonal 0)=0 := by ext i; simp [residueExponent,diagonal]
  rw [hz,zero_add,coeff_expand_smul]

lemma slice_expand_nonzero (p:BivariateSeries R) (k:Fin 3) (hk:k ≠ 0) :
    cubeSlice (expand 3 (by decide) p) (diagonal k)=0 := by
  ext d
  change coeff (residueExponent (diagonal k)+3 • d) (expand 3 (by decide) p)=0
  apply coeff_expand_of_not_dvd 3 (by decide) p (i:=0)
  intro hd
  obtain ⟨a,ha⟩ := hd
  have hb:=k.isLt
  have hn : k.val ≠ 0 := by intro h; apply hk; exact Fin.ext h
  simp [residueExponent,diagonal,Finsupp.smul_apply] at ha
  omega

/-- Concrete additive retraction formula on ambient formal series. -/
def rawRetraction (s:R) (p:BivariateSeries R) : SeriesNode (s^3) :=
  Ideal.Quotient.mk _ (cubeSlice p (diagonal 0))+
    algebraMap R _ s*Ideal.Quotient.mk _ (cubeSlice p (diagonal 1))+
    (algebraMap R _ s)^2*Ideal.Quotient.mk _ (cubeSlice p (diagonal 2))

lemma raw_expand (s:R) (p:BivariateSeries R) :
    rawRetraction s (expand 3 (by decide) p)=Ideal.Quotient.mk _ p := by
  simp [rawRetraction,slice_expand_zero,slice_expand_nonzero p 1 (by decide),
    slice_expand_nonzero p 2 (by decide)]

lemma slice_sub (p q:BivariateSeries R) (k:Fin 3) :
    cubeSlice (p-q) (diagonal k)=cubeSlice p (diagonal k)-cubeSlice q (diagonal k) := by
  ext d
  exact map_sub (coeff _) p q

lemma slice_C_mul (p:BivariateSeries R) (s:R) (k:Fin 3) :
    cubeSlice (C s*p) (diagonal k)=C s*cubeSlice p (diagonal k) := by
  ext d
  change coeff (residueExponent (diagonal k)+3 • d) (C s*p)=
    coeff d (C s*cubeSlice p (diagonal k))
  rw [coeff_C_mul,coeff_C_mul]
  rfl

lemma raw_node_multiple (s:R) (p:BivariateSeries R) :
    rawRetraction s (seriesNodeEquation s*p)=0 := by
  have h1 := slice_uv_successor p (0:Fin 2)
  have h2 := slice_uv_successor p (1:Fin 2)
  change cubeSlice (X 0*X 1*p) (diagonal 1)=cubeSlice p (diagonal 0) at h1
  change cubeSlice (X 0*X 1*p) (diagonal 2)=cubeSlice p (diagonal 1) at h2
  unfold seriesNodeEquation
  rw [sub_mul]
  unfold rawRetraction
  simp only [slice_sub,slice_C_mul,slice_uv_zero,h1,h2,map_sub,map_mul]
  change seriesU (s^3)*seriesV (s^3)*_ - algebraMap R _ s*_ +
    algebraMap R _ s*(_-algebraMap R _ s*_) +
    (algebraMap R _ s)^2*(_-algebraMap R _ s*_)=0
  rw [series_node_relation,map_pow]
  ring

/-- Actual completed cube-base injection, without domain/normality/grading premises. -/
lemma completedBaseMap_eq_zero (s:R) (b:SeriesNode (s^3))
    (hb:completedBaseMap s b=0) : b=0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [completedBaseMap_mk] at hb
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  have hh := congrArg (rawRetraction s) ha
  rw [raw_expand] at hh
  rw [mul_comm,raw_node_multiple] at hh
  exact hh.symm
theorem completedBaseMap_injective (s:R) : Function.Injective (completedBaseMap s) := by
  intro b c h
  apply sub_eq_zero.mp
  apply completedBaseMap_eq_zero s
  rw [map_sub,h,sub_self]
end ArithCoh.Parshin.PicardInvariantNormalization2
