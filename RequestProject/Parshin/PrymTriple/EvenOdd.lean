module
public import RequestProject.Parshin.PrymTriple.BlockCokernel
public import RequestProject.Parshin.PrymMixed.Ideal
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
variable {R : Type*} [CommRing R] {m : ℕ}

def evenMinor (M : Matrix (Fin 6) (Fin m) R) (s : Fin 5 → Fin m) :=
  M.submatrix Fin.castSucc s

def oddFunctional (t : R) : (Fin 6 → R) →ₗ[R] R ⧸ Ideal.span {t} :=
  (Ideal.span {t}).mkQ.comp (LinearMap.proj 5)

theorem even_odd_image (M : Matrix (Fin 6) (Fin m) R) (s : Fin 5 → Fin m)
    (o : Fin m) (t : R) (hs : IsUnit (evenMinor M s).det)
    (hz : ∀ j, M 5 (s j)=0) (ho : ∀ i, M i o=if i=5 then t else 0)
    (hall : ∀ j, t ∣ M 5 j) (y : Fin 6 → R) :
    y∈LinearMap.range M.mulVecLin ↔ t ∣ y 5 := by
  classical
  constructor
  · rintro ⟨v,rfl⟩
    change t ∣ ∑ j, M 5 j*v j
    exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hall j) _)
  · rintro ⟨z,hz'⟩
    let A := evenMinor M s
    let u := A⁻¹.mulVec (fun i : Fin 5 => y i.castSucc)
    let v : Fin 6 → R := ∑ j : Fin 5, u j • M.col (s j)
    have hm (j : Fin m) : M.col j∈LinearMap.range M.mulVecLin := by
      exact ⟨Pi.single j 1,by ext i; simp [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col]⟩
    have hv : v∈LinearMap.range M.mulVecLin :=
      Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hm (s j)))
    have he (i : Fin 5) : v i.castSucc=y i.castSucc := by
      change ∑ j, u j*M i.castSucc (s j)=y i.castSucc
      have h := congrFun (show A.mulVec u=(fun i : Fin 5 => y i.castSucc) by
        simp [u,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hs]) i
      simpa [A,evenMinor,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,mul_comm] using h
    have ho' : v 5=0 := by simp [v,Matrix.col,hz]
    have hy : y=v+z • M.col o := by
      ext i; fin_cases i
      all_goals simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,ho]
      · simpa using (he 0).symm
      · simpa using (he 1).symm
      · simpa using (he 2).symm
      · simpa using (he 3).symm
      · simpa using (he 4).symm
      · simp [ho',hz',mul_comm]
    rw [hy]
    exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ (hm o))

theorem oddFunctional_surjective (t : R) : Function.Surjective (oddFunctional t) := by
  intro y; obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨fun _ => a,rfl⟩

def evenOddCokernelEquiv (M : Matrix (Fin 6) (Fin m) R) (s : Fin 5 → Fin m)
    (o : Fin m) (t : R) (hs : IsUnit (evenMinor M s).det)
    (hz : ∀ j, M 5 (s j)=0) (ho : ∀ i, M i o=if i=5 then t else 0)
    (hall : ∀ j, t ∣ M 5 j) :
    ((Fin 6 → R) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[R] R ⧸ Ideal.span {t} := by
  have he : LinearMap.range M.mulVecLin=LinearMap.ker (oddFunctional t) := by
    ext y
    rw [even_odd_image M s o t hs hz ho hall y,LinearMap.mem_ker]
    change t ∣ y 5 ↔ Ideal.Quotient.mk (Ideal.span {t}) (y 5)=0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact (Submodule.quotEquivOfEq _ _ he).trans
    ((oddFunctional t).quotKerEquivOfSurjective (oddFunctional_surjective t))
theorem even_odd_fitting (M : Matrix (Fin 6) (Fin m) R) (s : Fin 5 → Fin m)
    (o : Fin m) (t : R) (hs : IsUnit (evenMinor M s).det)
    (hz : ∀ j, M 5 (s j)=0) (ho : ∀ i, M i o=if i=5 then t else 0)
    (hall : ∀ j, t ∣ M 5 j) : Envelope.minorIdeal M=Ideal.span {t} := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨u,rfl⟩
    change (M.submatrix id u).det∈Ideal.span {t}
    rw [Matrix.det_succ_row _ 5]
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_right
    apply Ideal.mul_mem_left
    exact Ideal.mem_span_singleton.mpr (hall (u j))
  · apply Ideal.span_le.mpr
    intro x hx
    have hx' : x=t := Set.mem_singleton_iff.mp hx
    rw [hx']
    let u : Fin 6 → Fin m := ![s 0,s 1,s 2,s 3,s 4,o]
    have he : (M.submatrix id u |>.submatrix (Fin.succAbove 5) (Fin.succAbove 5))=evenMinor M s := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hd : (M.submatrix id u).det=t*(evenMinor M s).det := by
      rw [Matrix.det_succ_row _ 5,Finset.sum_eq_single 5]
      · change (-1:R)^10*M 5 o*_=_
        rw [ho,if_pos rfl,he]; ring
      · intro j _ hj
        have hh : M 5 (u j)=0 := by
          fin_cases j <;> first | exact hz _ | exact False.elim (hj rfl)
        simp [Matrix.submatrix_apply,hh]
      · simp
    have hm : t*(evenMinor M s).det∈Envelope.minorIdeal M := hd ▸
      Ideal.subset_span (Set.mem_range.mpr ⟨u,rfl⟩)
    obtain ⟨U,hU⟩ := hs
    have ht := (Envelope.minorIdeal M).mul_mem_right (↑U⁻¹:R) hm
    rw [←hU,mul_assoc] at ht
    simpa using ht

end ArithCoh.Parshin.PrymTriple
