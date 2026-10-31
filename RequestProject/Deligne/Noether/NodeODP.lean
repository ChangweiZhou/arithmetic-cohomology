import RequestProject.Deligne.Noether.Regular2Length

/-! # Rational ordinary double points on a regular arithmetic surface (N13 / semistability)

`OrdinaryDoublePointLocal` is the consumer's `FaltingsModuliOrdinaryDoublePoint` (verbatim body).
`node_presentation_of_odp`: on a 2-dimensional regular local domain `A`, with `A/(π)` an ordinary
double point and `π = u·f·h`, `f, h ∈ 𝔪`: `u` is a unit and `𝔪 = (f,h)`; `ℓ(A/((f)+(h))) = 1`.
Proof: `ℓ(A/𝔪³) = 6` (`length_quot_pow`) against `ℓ(R/𝔪_R³) = 5` gives `π ∉ 𝔪³`, hence `u` a
unit and `f, h ∉ 𝔪²`; the reduced tangent cone (`n = 1`) excludes `h ≡ γf mod 𝔪²`.
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.Noether

/-- The consumer's ordinary double point (`FaltingsModuliOrdinaryDoublePoint`, rr/FaltingsIfaceModuli.lean
on `claude/gifted-allen-66nogn`), body copied verbatim: embedding dimension 2, dimension 1,
`ℓ(R/𝔪^{n+1}) = 2n+1`, reduced tangent cone. -/
def OrdinaryDoublePointLocal (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  (IsLocalRing.maximalIdeal R).spanFinrank = 2 ∧ ringKrullDim R = 1 ∧
  (∀ n : ℕ, Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ (n + 1)) =
    ((2 * n + 1 : ℕ) : ℕ∞)) ∧
  ∀ (n : ℕ) (f : R), f ∈ IsLocalRing.maximalIdeal R ^ n →
    f ^ 2 ∈ IsLocalRing.maximalIdeal R ^ (2 * n + 1) → f ∈ IsLocalRing.maximalIdeal R ^ (n + 1)

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- An element of `𝔪 = (x,y)` outside `𝔪²` is part of a two-element generating set. -/
theorem exists_pair_of_notMem_sq {x y f : A} (hm : maximalIdeal A = Ideal.span {x, y})
    (hf : f ∈ maximalIdeal A) (hf2 : f ∉ maximalIdeal A ^ 2) :
    ∃ z ∈ maximalIdeal A, maximalIdeal A = Ideal.span {f, z} := by
  have hxm : x ∈ maximalIdeal A := hm ▸ Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal A := hm ▸ Ideal.subset_span (by simp)
  have hf' := hf
  rw [hm, Ideal.mem_span_pair] at hf'
  obtain ⟨a, b, hab⟩ := hf'
  by_cases ha : IsUnit a
  · refine ⟨y, hym, le_antisymm ?_ ?_⟩
    · rw [hm, Ideal.span_le]
      intro w hw
      rcases hw with rfl | hw
      · have hinv : (↑ha.unit⁻¹ : A) * a = 1 := ha.val_inv_mul
        have hw' : w = ↑ha.unit⁻¹ * (f - b * y) := by linear_combination (↑ha.unit⁻¹ : A) * hab - w * hinv
        rw [hw']
        exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      · rw [Set.mem_singleton_iff.mp hw]; exact Ideal.subset_span (by simp)
    · rw [Ideal.span_le]
      intro w hw
      rcases hw with rfl | hw
      · exact hf
      · rw [Set.mem_singleton_iff.mp hw]; exact hym
  by_cases hb : IsUnit b
  · refine ⟨x, hxm, le_antisymm ?_ ?_⟩
    · rw [hm, Ideal.span_le]
      intro w hw
      rcases hw with rfl | hw
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff.mp hw]
        have hinv : (↑hb.unit⁻¹ : A) * b = 1 := hb.val_inv_mul
        have hw' : y = ↑hb.unit⁻¹ * (f - a * x) := by linear_combination (↑hb.unit⁻¹ : A) * hab - y * hinv
        rw [hw']
        exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    · rw [Ideal.span_le]
      intro w hw
      rcases hw with rfl | hw
      · exact hf
      · rw [Set.mem_singleton_iff.mp hw]; exact hxm
  exfalso
  apply hf2
  have ha' : a ∈ maximalIdeal A := (mem_maximalIdeal a).mpr ha
  have hb' : b ∈ maximalIdeal A := (mem_maximalIdeal b).mpr hb
  rw [← hab, pow_two]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ha' hxm) (Ideal.mul_mem_mul hb' hym)

/-- **Rational ordinary double point on a regular surface: the node presentation.**
`A` a 2-dimensional regular local domain, `φ : A ↠ R` with `ker φ = (π)` and `R` an ordinary
double point (`OrdinaryDoublePointLocal`), and `π = u·f·h` with `f, h ∈ 𝔪` (e.g. `(f)`, `(h)`
the two branches through the point). Then `u` is a unit, `𝔪 = (f, h)`, and the local intersection
length `ℓ(A/((f) + (h)))` is `1`. -/
theorem node_presentation_of_odp [IsNoetherianRing A] [IsDomain A]
    (hreg : (maximalIdeal A).spanFinrank = 2) (hdim : ringKrullDim A = 2)
    {R : Type*} [CommRing R] [IsLocalRing R] (φ : A →+* R) (hφ : Function.Surjective φ)
    (π : A) (hker : RingHom.ker φ = Ideal.span {π}) (hodp : OrdinaryDoublePointLocal R)
    (u f h : A) (hπ : π = u * f * h) (hf : f ∈ maximalIdeal A) (hh : h ∈ maximalIdeal A) :
    IsUnit u ∧ maximalIdeal A = Ideal.span {f, h} ∧
      Module.length A (A ⧸ (Ideal.span {f} ⊔ Ideal.span {h})) = 1 := by
  set m := maximalIdeal A with hmdef
  obtain ⟨x, y, hm, hx, -⟩ := exists_regular2_params hreg
  have hB := quot_cancel_of_regular2 hm hdim
  have hI : (Ideal.span {x, y}).IsMaximal := hm ▸ maximalIdeal.isMaximal A
  have h6 : Module.length A (A ⧸ m ^ 3) = 6 := by
    rw [hmdef, hm, length_quot_pow hB hx hI 3]; rfl
  have h5 : Module.length A (A ⧸ (m ^ 3 ⊔ Ideal.span {π})) = 5 := by
    rw [← hker, ← length_quot_maximalIdeal_pow_of_surjective φ hφ 3, hodp.2.2.1 2]; rfl
  have hm3 : ∀ a b c : A, a ∈ m → b ∈ m → c ∈ m → a * b * c ∈ m ^ 3 := by
    intro a b c ha hb hc
    rw [pow_succ, pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc
  have hπ3 : π ∉ m ^ 3 := by
    intro h3
    have : m ^ 3 ⊔ Ideal.span {π} = m ^ 3 :=
      sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h3)
    rw [this, h6] at h5
    exact absurd h5 (by decide)
  have hu : IsUnit u := by
    by_contra hu
    exact hπ3 (hπ ▸ hm3 u f h ((mem_maximalIdeal u).mpr hu) hf hh)
  have hf2 : f ∉ m ^ 2 := by
    intro hf2
    apply hπ3
    rw [hπ, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hf2) hh
  have hh2 : h ∉ m ^ 2 := by
    intro hh2
    apply hπ3
    rw [hπ, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hf) hh2
  have hπ2 : π ∈ m ^ 2 := by
    rw [hπ, mul_assoc, pow_two]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hf hh)
  have hcomap : ∀ (k : ℕ) (z : A), φ z ∈ maximalIdeal R ^ k ↔ z ∈ m ^ k ⊔ Ideal.span {π} := by
    intro k z
    rw [← hker, ← comap_maximalIdeal_pow φ hφ k, Ideal.mem_comap]
  have htc : ∀ g ∈ m, g ^ 2 ∈ m ^ 3 ⊔ Ideal.span {π} → g ∈ m ^ 2 := by
    intro g hg hg2
    have h1 : φ g ∈ maximalIdeal R ^ 1 := by
      rw [pow_one, ← map_maximalIdeal_of_surjective φ hφ]; exact Ideal.mem_map_of_mem φ hg
    have h2 : φ g ^ 2 ∈ maximalIdeal R ^ (2 * 1 + 1) := by
      rw [← map_pow]; exact (hcomap 3 _).mpr hg2
    have h3 := (hcomap 2 g).mp (hodp.2.2.2 1 (φ g) h1 h2)
    exact (sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hπ2)) h3
  obtain ⟨z, hz, hfz⟩ := exists_pair_of_notMem_sq hm hf hf2
  have hh' := hh
  rw [hmdef, hfz, Ideal.mem_span_pair] at hh'
  obtain ⟨γ, δ, hγδ⟩ := hh'
  have hspan : m = Ideal.span {f, h} := by
    by_cases hδ : IsUnit δ
    · refine le_antisymm ?_ ?_
      · rw [hmdef, hfz, Ideal.span_le]
        intro w hw
        rcases hw with rfl | hw
        · exact Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff.mp hw]
          have hinv : (↑hδ.unit⁻¹ : A) * δ = 1 := hδ.val_inv_mul
          have hw' : z = ↑hδ.unit⁻¹ * (h - γ * f) := by
            linear_combination (↑hδ.unit⁻¹ : A) * hγδ - z * hinv
          rw [hw']
          exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      · rw [Ideal.span_le]
        intro w hw
        rcases hw with rfl | hw
        · exact hf
        · rw [Set.mem_singleton_iff.mp hw]; exact hh
    · exfalso
      have hδm : δ ∈ m := (mem_maximalIdeal δ).mpr hδ
      have hγ : IsUnit γ := by
        by_contra hγ
        apply hh2
        rw [← hγδ, pow_two]
        exact Ideal.add_mem _ (Ideal.mul_mem_mul ((mem_maximalIdeal γ).mpr hγ) hf)
          (Ideal.mul_mem_mul hδm hz)
      apply hf2
      apply htc f hf
      have hv : (↑(hu.unit * hγ.unit)⁻¹ : A) * (u * γ) = 1 := by
        rw [← IsUnit.unit_mul]; exact (hu.mul hγ).val_inv_mul
      have hf2eq : f ^ 2 = ↑(hu.unit * hγ.unit)⁻¹ * (π - u * f * δ * z) := by
        rw [hπ, ← hγδ]; linear_combination (-(f ^ 2)) * hv
      rw [hf2eq]
      refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mem_sup_right
        (Ideal.mem_span_singleton_self π)) (Ideal.mem_sup_left ?_))
      exact hm3 (u * f) δ z (Ideal.mul_mem_left _ _ hf) hδm hz
  refine ⟨hu, hspan, ?_⟩
  rw [← Ideal.span_insert, ← hspan]
  haveI : IsSimpleModule A (A ⧸ m) := isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal A).out
  exact Module.length_eq_one A (A ⧸ m)

end ArithCoh.Deligne.Noether
