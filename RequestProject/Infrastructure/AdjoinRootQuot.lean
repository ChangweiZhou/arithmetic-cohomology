import Mathlib.RingTheory.AdjoinRoot

/-!
# Kernels of base changes of `AdjoinRoot`, and non-zero-divisors

General infrastructure.
* `mk_mem_map_of_iff`: `mk f p ∈ I·R[α]` iff `f mod I ∣ p mod I`.
* `mk_mem_map_ker_iff`: the same for `I = ker ρ`, with `ρ : R → A` surjective.
* `of_mem_nonZeroDivisors`: for `f` monic, a non-zero-divisor of `R` stays a non-zero-divisor in
  `R[X]/(f)`.
-/

noncomputable section

open Polynomial

namespace ArithCoh.Infrastructure

variable {R : Type*} [CommRing R] (f : R[X])

theorem mk_mem_map_of_iff (I : Ideal R) (p : R[X]) :
    AdjoinRoot.mk f p ∈ I.map (AdjoinRoot.of f) ↔
      f.map (Ideal.Quotient.mk I) ∣ p.map (Ideal.Quotient.mk I) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,
    ← (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I f).map_eq_zero_iff,
    AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot_mk_of, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

theorem map_dvd_iff_of_surjective {A : Type*} [CommRing A] (ρ : R →+* A)
    (hρ : Function.Surjective ρ) (p : R[X]) :
    f.map ρ ∣ p.map ρ ↔
      f.map (Ideal.Quotient.mk (RingHom.ker ρ)) ∣ p.map (Ideal.Quotient.mk (RingHom.ker ρ)) := by
  set e := RingHom.quotientKerEquivOfSurjective hρ
  have hm : ∀ q : R[X], q.map ρ =
      (q.map (Ideal.Quotient.mk (RingHom.ker ρ))).map (e : (R ⧸ RingHom.ker ρ) →+* A) := by
    intro q
    rw [Polynomial.map_map]
    rfl
  rw [hm f, hm p]
  constructor
  · intro h
    have hid : ∀ q : (R ⧸ RingHom.ker ρ)[X],
        (q.map (e : (R ⧸ RingHom.ker ρ) →+* A)).map (e.symm : A →+* (R ⧸ RingHom.ker ρ)) = q := by
      intro q
      rw [Polynomial.map_map]
      ext n
      simp
    have := Polynomial.map_dvd (e.symm : A →+* (R ⧸ RingHom.ker ρ)) h
    rwa [hid, hid] at this
  · exact Polynomial.map_dvd _

theorem mk_mem_map_ker_iff {A : Type*} [CommRing A] (ρ : R →+* A) (hρ : Function.Surjective ρ)
    (p : R[X]) :
    AdjoinRoot.mk f p ∈ (RingHom.ker ρ).map (AdjoinRoot.of f) ↔ f.map ρ ∣ p.map ρ := by
  rw [mk_mem_map_of_iff, map_dvd_iff_of_surjective f ρ hρ]

/-- A non-zero-divisor of `R` stays a non-zero-divisor in `R[X]/(f)` for monic `f`. -/
theorem of_mem_nonZeroDivisors (hf : f.Monic) {h : R} (hh : h ∈ nonZeroDivisors R) :
    AdjoinRoot.of f h ∈ nonZeroDivisors (AdjoinRoot f) := by
  have b := (AdjoinRoot.powerBasis' hf).basis
  rw [mem_nonZeroDivisors_iff]
  have key : ∀ y : AdjoinRoot f, AdjoinRoot.of f h * y = 0 → y = 0 := by
    intro y hy
    have hy' : h • y = 0 := by rw [Algebra.smul_def]; exact hy
    refine b.ext_elem fun i => ?_
    have := congrArg (fun z => b.repr z i) hy'
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    simpa using (mem_nonZeroDivisors_iff.mp hh).1 _ this
  exact ⟨fun y hy => key y hy, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

end ArithCoh.Infrastructure
