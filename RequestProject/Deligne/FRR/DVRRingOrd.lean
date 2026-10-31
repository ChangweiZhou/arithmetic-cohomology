import RequestProject.Deligne.FRR.PrimeQuotLength
import Mathlib.RingTheory.DiscreteValuationRing.Basic


/-! # FRR M5b, R3 (worker wF2): `Ring.ord` in a DVR and under ring isomorphisms

Bridge from FRR's DVR order (`frrCanonicalOrdFun_eq`: any presentation `u · ϖ^k` computes it) to
`Ring.ord`: `exists_eq_unit_mul_pow_ring_ord` gives `r = u · ϖ^{(Ring.ord R r).toNat}`, and
`ring_ord_ringEquiv` moves `Ring.ord` along `𝒪_{X,q} ≅ (𝒪_{X,x})_{I_q}`.
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.FRR

/-- `Ring.ord` is invariant under ring isomorphisms. -/
theorem ring_ord_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    Ring.ord S (e r) = Ring.ord R r := by
  letI : Algebra R S := e.toRingHom.toAlgebra
  unfold Ring.ord
  have hJ : Ideal.span {e r} = (Ideal.span {r}).map e := by
    rw [Ideal.map_span, Set.image_singleton]
  let φ : (R ⧸ Ideal.span {r}) ≃ₐ[R] (S ⧸ Ideal.span {e r}) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv _ _ e hJ) (fun x => rfl)
  rw [← ArithCoh.Deligne.Noether.length_restrictScalars_of_surjective (R := R) (S := S)
    (S ⧸ Ideal.span {e r}) e.surjective]
  exact φ.toLinearEquiv.length_eq.symm

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- In a DVR, `Ring.ord (u ϖⁿ) = n`. -/
theorem ring_ord_unit_mul_pow {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ) (n : ℕ) :
    Ring.ord R ((u : R) * ϖ ^ n) = n := by
  have h1 : Ring.ord R ϖ = 1 := by
    unfold Ring.ord
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
    exact (maximalIdeal.isMaximal R).out
  rw [← Multiset.prod_replicate, multiset_prod_additive (Ring.ord R) (· ≠ 0)
    (fun a b hb => Ring.ord_mul R (mem_nonZeroDivisors_of_ne_zero hb))
    (fun v hv => ring_ord_of_isUnit hv) u u.isUnit _
    (fun q hq => (Multiset.eq_of_mem_replicate hq).symm ▸ hϖ.ne_zero)]
  simp [Multiset.map_replicate, h1]

/-- **DVR bridge.** A nonzero `r` is `u · ϖ^{ord r}` with `ord = Ring.ord R`. -/
theorem exists_eq_unit_mul_pow_ring_ord {ϖ : R} (hϖ : Irreducible ϖ) {r : R} (hr : r ≠ 0) :
    ∃ u : Rˣ, r = (u : R) * ϖ ^ (Ring.ord R r).toNat := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  exact ⟨u, by rw [ring_ord_unit_mul_pow hϖ u n, ENat.toNat_coe]⟩

end ArithCoh.Deligne.FRR
