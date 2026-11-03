import RequestProject.Mumford.UniversalWeierstrass.DivisorZ

/-!
# The symbol is multiplicative in the divisor

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §21 and the committed receipt.

For `f`, `g` with monic polar parts, `div(fg) = div f + div g`, and the norm along `V(fg)` is the
product of the norms along `V(f)` and `V(g)`:

  `norm_mul_divisor : Nm_{V(fg)}(h) = Nm_{V(f)}(h) · Nm_{V(g)}(h)`.

The proof uses the exact sequence `0 → O/(g) --f--> O/(fg) → O/(f) → 0` and Mathlib's
`LinearMap.det_eq_det_mul_det`. Together with `symbolOf_mul_right`, this makes the norm-convention
symbol `⟨div f, h⟩` bimultiplicative.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] {W : WeierstrassCurve k}

variable {f g : ZRing W} {w w' : ℕ}

/-- `fg` has monic polar part of order `w + w'`. -/
theorem MonicPolar.mul (hf : MonicPolar f w) (hg : MonicPolar g w') : MonicPolar (f * g) (w + w') where
  mem := by rw [map_mul]; push_cast; exact mul_mem_Fil hf.mem hg.mem
  lc_one := by
    rw [map_mul]; push_cast
    rw [lc_mul hf.mem hg.mem, hf.lc_one, hg.lc_one, one_mul]
  two_le := by have := hf.two_le; omega

/-- A function with monic polar part is a non-zero-divisor. -/
theorem MonicPolar.mul_eq_zero (hf : MonicPolar f w) {a : ZRing W} (ha : f * a = 0) : a = 0 := by
  by_contra hne
  have hne' : resZ W a ≠ 0 := fun h0 => hne (resZ_injective W (by rw [h0, map_zero]))
  obtain ⟨t, ht, hlc⟩ := exists_top hne'
  have h1 : lc W (t + w) (resZ W (f * a)) = lc W t (resZ W a) := by
    rw [map_mul]; exact hf.shifts.lc_eq ht
  rw [ha, map_zero, map_zero] at h1
  exact hlc h1.symm

section Instances

variable (hf : MonicPolar f w)

include hf in
/-- `O/(f)` is finite free over the base. -/
lemma quot_free : Module.Free k (ZRing W ⧸ Ideal.span {f}) := .of_basis (zeroDivisor hf).basis
include hf in
lemma quot_finite : Module.Finite k (ZRing W ⧸ Ideal.span {f}) := .of_basis (zeroDivisor hf).basis

end Instances

variable (hf : MonicPolar f w) (hg : MonicPolar g w')

/-- `O/(g) → O/(fg)`, `[a] ↦ [f a]`. -/
def mulFMap (f g : ZRing W) : (ZRing W ⧸ Ideal.span {g}) →ₗ[k] (ZRing W ⧸ Ideal.span {f * g}) :=
  (Submodule.mapQ (Ideal.span {g}) (Ideal.span {f * g}) (LinearMap.mulLeft (ZRing W) f) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact Ideal.mem_span_singleton'.mpr ⟨c, by simp only [LinearMap.mulLeft_apply]; ring⟩)).restrictScalars k

lemma mulFMap_mk (a : ZRing W) :
    mulFMap f g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f * a) := rfl

include hf in
lemma mulFMap_injective : Function.Injective (mulFMap (k := k) f g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mulFMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx
  obtain ⟨c, hc⟩ := hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  refine ⟨c, ?_⟩
  have : f * (c * g - a) = 0 := by rw [mul_sub, ← hc]; ring
  exact sub_eq_zero.mp (hf.mul_eq_zero this)

/-- `O/(fg) → O/(f)`. -/
def projF (f g : ZRing W) : (ZRing W ⧸ Ideal.span {f * g}) →ₗ[k] (ZRing W ⧸ Ideal.span {f}) :=
  (Submodule.mapQ (Ideal.span {f * g}) (Ideal.span {f}) LinearMap.id (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact Ideal.mem_span_singleton'.mpr ⟨c * g, by ring⟩)).restrictScalars k

lemma projF_mk (a : ZRing W) : projF f g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

lemma projF_surjective : Function.Surjective (projF (k := k) f g) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

lemma ker_projF : LinearMap.ker (projF (k := k) f g) = LinearMap.range (mulFMap f g) := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.mem_ker, projF_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton',
    LinearMap.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨Ideal.Quotient.mk _ c, by rw [mulFMap_mk, ← hc, mul_comm c f]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [mulFMap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
    obtain ⟨d, hd⟩ := hy
    exact ⟨c - d * g, by linear_combination -hd⟩

include hf hg in
/-- **`Nm_{V(fg)}(h) = Nm_{V(f)}(h) · Nm_{V(g)}(h)`.** -/
theorem norm_mul_divisor (h : ZRing W) :
    letI := quot_free (hf.mul hg); letI := quot_finite (hf.mul hg)
    letI := quot_free hf; letI := quot_finite hf
    letI := quot_free hg; letI := quot_finite hg
    Algebra.norm k (Ideal.Quotient.mk (Ideal.span {f * g}) h) =
      Algebra.norm k (Ideal.Quotient.mk (Ideal.span {f}) h) *
        Algebra.norm k (Ideal.Quotient.mk (Ideal.span {g}) h) := by
  letI := quot_free (hf.mul hg); letI := quot_finite (hf.mul hg)
  letI := quot_free hf; letI := quot_finite hf
  letI := quot_free hg; letI := quot_finite hg
  set V := ZRing W ⧸ Ideal.span {f * g}
  set Wsub : Submodule k V := LinearMap.range (mulFMap f g)
  let eW : (ZRing W ⧸ Ideal.span {g}) ≃ₗ[k] Wsub :=
    LinearEquiv.ofInjective _ (mulFMap_injective hf)
  let eQ : (V ⧸ Wsub) ≃ₗ[k] (ZRing W ⧸ Ideal.span {f}) :=
    (Submodule.quotEquivOfEq _ _ (ker_projF (f := f) (g := g)).symm).trans
      (LinearMap.quotKerEquivOfSurjective _ projF_surjective)
  haveI : Module.Free k Wsub := .of_equiv eW
  haveI : Module.Finite k Wsub := .equiv eW
  haveI : Module.Free k (V ⧸ Wsub) := .of_equiv eQ.symm
  have hlm : ∀ (S : Type _) [CommRing S] [Algebra k S] (x : S),
      Algebra.lmul k S x = LinearMap.mulLeft k x := fun _ _ _ _ => rfl
  set e : V →ₗ[k] V := LinearMap.mulLeft k (Ideal.Quotient.mk _ h)
  have he : Wsub ≤ Wsub.comap e := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (h * a), ?_⟩
    simp only [e, LinearMap.mulLeft_apply]
    rw [mulFMap_mk, mulFMap_mk, ← map_mul]
    congr 1; ring
  have h1 : LinearMap.restrict e he = eW.toLinearMap ∘ₗ
      LinearMap.mulLeft k (Ideal.Quotient.mk (Ideal.span {g}) h) ∘ₗ eW.symm.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := eW.surjective x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply]
    apply Subtype.ext
    simp only [LinearMap.restrict_apply, e, LinearMap.mulLeft_apply]
    change Ideal.Quotient.mk _ h * mulFMap f g (Ideal.Quotient.mk _ a) =
      mulFMap f g (Ideal.Quotient.mk _ (h * a))
    rw [mulFMap_mk, mulFMap_mk, ← map_mul]
    congr 1; ring
  have h2 : Wsub.mapQ Wsub e he = eQ.symm.toLinearMap ∘ₗ
      LinearMap.mulLeft k (Ideal.Quotient.mk (Ideal.span {f}) h) ∘ₗ eQ.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply eQ.injective
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, Submodule.mapQ_apply, LinearMap.mulLeft_apply, e]
    have hq : ∀ b : ZRing W, eQ (Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {f * g}) b)) =
        Ideal.Quotient.mk _ b := fun _ => rfl
    rw [← map_mul, hq, hq, map_mul]
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, hlm, hlm, hlm,
    LinearMap.det_eq_det_mul_det Wsub e he, h1, h2, LinearMap.det_conj, mul_comm]
  congr 1
  have := LinearMap.det_conj (LinearMap.mulLeft k (Ideal.Quotient.mk (Ideal.span {f}) h)) eQ.symm
  rwa [LinearEquiv.symm_symm] at this

end ArithCoh.UniversalWeierstrass
