import RequestProject.Deligne.StepComp
import RequestProject.Deligne.Canonicity

/-!
# Reciprocity in determinant form on curves finite over `ℙ¹_R` (D3d-2c)

For a curve `C` finite and locally free over `ℙ¹_R` (`P1Cover`, connected base) and a moving
section `σ = (σ₀, 1 + y c)` of `L_w` (`MovSec`), the **frame step**
`fstep σ y : λ(L_{y w}) ≃ λ(L_y) ⊗ det(A₀/σ₀)` is D3d-2a's normalized step `stepN` followed by
the chart-`0` frame. We prove:

* `fstep_comp`: frame steps compose, `σ` then `τ` being the step along the product `τ₀σ₀`
  through `det(A₀/σ₀) ⊗ det(A₀/τ₀) ≃ det(A₀/τ₀σ₀)` (from D3d-2b's `stepN_comp`);
* `fstep_commute`: the steps along `σ` and `ξ` commute up to `commΔ σ ξ`, an isomorphism
  `det σ ⊗ det ξ ≃ det ξ ⊗ det σ` that does **not** depend on the bundle (the two filtrations
  of `A₀/σ₀ξ₀`);
* `reciprocity`: for two moving sections `ξ`, `ξ'` of the same `L_u`,
  `T_{ξ'} T_ξ⁻¹ = χ(y) · (1 ⊗ ρ)` on `λ(L_y) ⊗ det ξ` for every `y`, with one fixed `ρ` and a
  **character** `χ` of `A₀₁ˣ` (`chi_mul`, `chi_one`).

The proof of `chi_mul` is the square argument (`square_compare`): `r_{yz} = e_σ r_y` whenever `L_z`
has a moving section `σ`; the denominator sections `eₙ = (x₀ⁿ, 1)` of `L_{xⁿ}` and the uniform
moving lemma (`exists_section`) give multiplicativity for all `a, b`. This is the form of Weil
reciprocity used for the canonicity of `⟨ , ⟩` (D3d-3).
-/

noncomputable section

open TensorProduct exteriorPower Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

/-! ### Multiplication and reduction between principal quotients -/

section Quot

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]

/-- Multiplication by `b`: `A/(a) → A/(c)` when `(c) ∋ b a`. -/
def mulQ (a b c : A) (h : ∃ t, b * a = t * c) : (A ⧸ Ideal.span {a}) →ₗ[R] (A ⧸ Ideal.span {c}) :=
  (Submodule.mapQ (Ideal.span {a}) (Ideal.span {c}) (LinearMap.mulLeft A b) (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    obtain ⟨t, ht⟩ := h
    exact Ideal.mem_span_singleton'.mpr ⟨t, by rw [LinearMap.mulLeft_apply, ht]⟩)).restrictScalars R

@[simp] lemma mulQ_mk (a b c : A) (h : ∃ t, b * a = t * c) (x : A) :
    mulQ (R := R) a b c h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b * x) := rfl

/-- Reduction `A/(c) → A/(b)` when `c ∈ (b)`. -/
def redQ (c b : A) (h : ∃ t, c = t * b) : (A ⧸ Ideal.span {c}) →ₗ[R] (A ⧸ Ideal.span {b}) :=
  (Submodule.mapQ (Ideal.span {c}) (Ideal.span {b}) LinearMap.id (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    obtain ⟨t, ht⟩ := h
    exact Ideal.mem_span_singleton'.mpr ⟨t, ht.symm⟩)).restrictScalars R

@[simp] lemma redQ_mk (c b : A) (h : ∃ t, c = t * b) (x : A) :
    redQ (R := R) c b h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

/-- **`0 → A/(a) →(b·) A/(ba) → A/(b) → 0`** for `b` regular. -/
theorem ses_mulQ_redQ (a b : A) (hb : ∀ x, b * x = 0 → x = 0) :
    ShortExact (mulQ (R := R) a b (b * a) ⟨1, by ring⟩) (redQ (R := R) (b * a) b ⟨a, by ring⟩) where
  inj := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [mulQ_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx
    obtain ⟨t, ht⟩ := hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    exact ⟨t, by have := hb (x - a * t) (by linear_combination -ht); linear_combination -this⟩
  exact y := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [redQ_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Ideal.Quotient.mk _ t, by rw [mulQ_mk]; congr 1; ring⟩
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [mulQ_mk, Ideal.Quotient.eq] at hx
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hx
      exact ⟨x - t * a, by linear_combination (-1 : A) * ht⟩
  surj y := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩

end Quot


/-! ### Composition of moving sections on the cover -/

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R)

/-- The section `ρ₀ s₀ = w ρ₁(1 + y c)` is regular on `A₀`. -/
lemma mov_regular (w : C.A01ˣ) {s0 : C.A0} {c : C.A1} (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c))
    (x : C.A0) (hx : s0 * x = 0) : x = 0 := by
  apply C.ρ0_injective
  rw [map_zero]
  apply C.one_add_y_mul_regular01 c
  have hwi : (↑w⁻¹ : C.A01) * ↑w = 1 := Units.inv_mul w
  have h1 : C.ρ0 s0 * C.ρ0 x = 0 := by rw [← map_mul, hx, map_zero]
  rw [hs] at h1
  linear_combination (↑w⁻¹ : C.A01) * h1 - (C.ρ1 (1 + C.y1 * c) * C.ρ0 x) * hwi

/-- The product of two moving sections is a moving section. -/
lemma mov_mul (w1 w2 : C.A01ˣ) {a0 b0 : C.A0} {c1 c2 : C.A1}
    (ha : C.ρ0 a0 = ↑w1 * C.ρ1 (1 + C.y1 * c1)) (hb : C.ρ0 b0 = ↑w2 * C.ρ1 (1 + C.y1 * c2)) :
    C.ρ0 (b0 * a0) = ↑(w1 * w2) * C.ρ1 (1 + C.y1 * (c1 + c2 + C.y1 * c1 * c2)) := by
  rw [map_mul, ha, hb, Units.val_mul]
  simp only [map_add, map_one, map_mul]
  ring

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- `Γ` along a moving section is determined by its first component. -/
lemma sDiv_V_ext (u v w : C.A01ˣ) (hv : (v : C.A01) = u * w) {s0 : C.A0} {c : C.A1}
    (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) (x y : (C.sDiv u v w hv hs).V)
    (h : x.1.1 = y.1.1) : x = y :=
  (C.sV u v w hs hv).injective h

section Comp

variable (u v1 v2 w1 w2 : C.A01ˣ) (hv1 : (v1 : C.A01) = u * w1) (hv2 : (v2 : C.A01) = v1 * w2)
  (hv : (v2 : C.A01) = u * ↑(w1 * w2)) {a0 b0 : C.A0} {c1 c2 : C.A1}
  (ha : C.ρ0 a0 = ↑w1 * C.ρ1 (1 + C.y1 * c1)) (hb : C.ρ0 b0 = ↑w2 * C.ρ1 (1 + C.y1 * c2))

/-- `K`-level multiplication by `(b₀, 1 + y c₂)`. -/
def compκ : (C.sDiv u v1 w1 hv1 ha).K0 →ₗ[R] (C.sDiv u v2 (w1 * w2) hv (C.mov_mul w1 w2 ha hb)).K0 :=
  LinearMap.prodMap (mulQ a0 b0 (b0 * a0) ⟨1, by ring⟩)
    (mulQ (1 + C.y1 * c1) (1 + C.y1 * c2) (1 + C.y1 * (c1 + c2 + C.y1 * c1 * c2)) ⟨1, by ring⟩)

/-- `K`-level reduction. -/
def compμ : (C.sDiv u v2 (w1 * w2) hv (C.mov_mul w1 w2 ha hb)).K0 →ₗ[R]
    (C.sDiv v1 v2 w2 hv2 hb).K0 :=
  LinearMap.prodMap (redQ (b0 * a0) b0 ⟨a0, by ring⟩)
    (redQ (1 + C.y1 * (c1 + c2 + C.y1 * c1 * c2)) (1 + C.y1 * c2) ⟨1 + C.y1 * c1, by ring⟩)

end Comp

end P1Cover


/-- Transport of a short exact sequence along isomorphisms. -/
lemma ShortExact.of_conj {R : Type u} [CommRing R] {A B C A' B' C' : Type u} [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup A']
    [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
    {i : A →ₗ[R] B} {π : B →ₗ[R] C} {i' : A' →ₗ[R] B'} {π' : B' →ₗ[R] C'}
    (eA : A' ≃ₗ[R] A) (eB : B' ≃ₗ[R] B) (eC : C' ≃ₗ[R] C) (hi : ∀ x, eB (i' x) = i (eA x))
    (hπ : ∀ y, eC (π' y) = π (eB y)) (h : ShortExact i π) : ShortExact i' π' where
  inj x y hxy := eA.injective (h.inj (by rw [← hi, ← hi, hxy]))
  exact y := by
    constructor
    · intro hy
      have : π (eB y) = 0 := by rw [← hπ, hy, map_zero]
      obtain ⟨x, hx⟩ := (h.exact _).mp this
      refine ⟨eA.symm x, eB.injective ?_⟩
      rw [hi, LinearEquiv.apply_symm_apply, hx]
    · rintro ⟨x, rfl⟩
      apply eC.injective
      rw [hπ, hi, map_zero]
      exact (h.exact _).mpr ⟨_, rfl⟩
  surj z := by
    obtain ⟨y, hy⟩ := h.surj (eC z)
    exact ⟨eB.symm y, eC.injective (by rw [hπ, LinearEquiv.apply_symm_apply, hy])⟩

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

lemma dKs_mk (v w : C.A01ˣ) {s0 : C.A0} {s1 : C.A1} (hs : C.ρ0 s0 = ↑w * C.ρ1 s1) (a : C.A0)
    (c : C.A1) :
    C.dKs v w hs (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ c) =
      Ideal.Quotient.mk _ ((v : C.A01) * C.ρ1 c - C.ρ0 a) := by
  simp [dKs, map_sub, map_mul]

section Comp

variable (u v1 v2 w1 w2 : C.A01ˣ) (hv1 : (v1 : C.A01) = u * w1) (hv2 : (v2 : C.A01) = v1 * w2)
  (hv : (v2 : C.A01) = u * ↑(w1 * w2)) {a0 b0 : C.A0} {c1 c2 : C.A1}
  (ha : C.ρ0 a0 = ↑w1 * C.ρ1 (1 + C.y1 * c1)) (hb : C.ρ0 b0 = ↑w2 * C.ρ1 (1 + C.y1 * c2))

include hv2 in
/-- `Γ` along the first section into `Γ` along the product. -/
def compJ : (C.sDiv u v1 w1 hv1 ha).V →ₗ[R] (C.sDiv u v2 (w1 * w2) hv (C.mov_mul w1 w2 ha hb)).V :=
  LinearMap.codRestrict _ (C.compκ u v1 v2 w1 w2 hv1 hv ha hb ∘ₗ Submodule.subtype _) (fun x => by
    obtain ⟨⟨α, β⟩, hx⟩ := x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective α
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective β
    have hx' := LinearMap.mem_ker.mp hx
    change C.dKs v1 w1 ha (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ c) = 0 at hx'
    rw [dKs_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx'
    obtain ⟨t, ht⟩ := hx'
    rw [LinearMap.mem_ker]
    change C.dKs v2 (w1 * w2) (C.mov_mul w1 w2 ha hb) (Ideal.Quotient.mk _ (b0 * a), Ideal.Quotient.mk _ ((1 + C.y1 * c2) * c)) = 0
    rw [dKs_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨t, ?_⟩
    rw [map_mul, map_mul, map_mul, hv2]
    linear_combination C.ρ0 b0 * ht + ((v1 : C.A01) * C.ρ1 c) * hb)

/-- `Γ` along the product onto `Γ` along the second section. -/
def compQ : (C.sDiv u v2 (w1 * w2) hv (C.mov_mul w1 w2 ha hb)).V →ₗ[R] (C.sDiv v1 v2 w2 hv2 hb).V :=
  LinearMap.codRestrict _ (C.compμ u v1 v2 w1 w2 hv2 hv ha hb ∘ₗ Submodule.subtype _) (fun x => by
    obtain ⟨⟨α, β⟩, hx⟩ := x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective α
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective β
    have hx' := LinearMap.mem_ker.mp hx
    change C.dKs v2 (w1 * w2) (C.mov_mul w1 w2 ha hb) (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ c) = 0 at hx'
    rw [dKs_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx'
    obtain ⟨t, ht⟩ := hx'
    rw [LinearMap.mem_ker]
    change C.dKs v2 w2 hb (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ c) = 0
    rw [dKs_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    exact ⟨t * C.ρ0 a0, by rw [← ht, map_mul]; ring⟩)

theorem comp_ses :
    ShortExact (C.compJ (u := u) (v1 := v1) (v2 := v2) (w1 := w1) (w2 := w2) (hv1 := hv1)
        (hv2 := hv2) (hv := hv) (ha := ha) (hb := hb))
      (C.compQ (u := u) (v1 := v1) (v2 := v2) (w1 := w1) (w2 := w2) (hv2 := hv2)
        (hv := hv) (ha := ha) (hb := hb)) :=
  ShortExact.of_conj (C.sV u v1 w1 ha hv1) (C.sV u v2 (w1 * w2) (C.mov_mul w1 w2 ha hb) hv)
    (C.sV v1 v2 w2 hb hv2) (fun x => rfl) (fun y => rfl)
    (ses_mulQ_redQ a0 b0 (C.mov_regular w2 hb))

end Comp

end P1Cover


namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

section Comp

variable (u v1 v2 w1 w2 : C.A01ˣ) (hv1 : (v1 : C.A01) = u * w1) (hv2 : (v2 : C.A01) = v1 * w2)
  (hv : (v2 : C.A01) = u * ↑(w1 * w2)) {a0 b0 : C.A0} {c1 c2 : C.A1}
  (ha : C.ρ0 a0 = ↑w1 * C.ρ1 (1 + C.y1 * c1)) (hb : C.ρ0 b0 = ↑w2 * C.ρ1 (1 + C.y1 * c2))

set_option maxHeartbeats 4000000 in
/-- **Composition of moving-section steps, in chart frames**: the normalized steps along `a`
then `b` compose to the normalized step along `b a`, with
`det(A₀/b₀a₀) = det(A₀/a₀) ⊗ det(A₀/b₀)` from `0 → A₀/a₀ →(b₀·) A₀/b₀a₀ → A₀/b₀ → 0`. -/
theorem sDiv_stepN_comp {d1 d2 : ℕ}
    [Module.Finite R (C.A0 ⧸ Ideal.span {a0})] [Module.Projective R (C.A0 ⧸ Ideal.span {a0})]
    [Module.Finite R (C.A0 ⧸ Ideal.span {b0})] [Module.Projective R (C.A0 ⧸ Ideal.span {b0})]
    (hd1 : HasRank (R := R) (C.A0 ⧸ Ideal.span {a0}) d1)
    (hd2 : HasRank (R := R) (C.A0 ⧸ Ideal.span {b0}) d2) (φ : (C.L u).lam)
    (α : ⋀[R]^d1 (C.A0 ⧸ Ideal.span {a0})) (β : ⋀[R]^d2 (C.A0 ⧸ Ideal.span {b0})) :
    ((C.sDiv v1 v2 w2 hv2 hb).stepN (HasRank.of_equiv (C.sV v1 v2 w2 hb hv2).symm hd2)).symm
        (((C.sDiv u v1 w1 hv1 ha).stepN (HasRank.of_equiv (C.sV u v1 w1 ha hv1).symm hd1)).symm
          (φ ⊗ₜ map d1 (C.sV u v1 w1 ha hv1).symm.toLinearMap α) ⊗ₜ
            map d2 (C.sV v1 v2 w2 hb hv2).symm.toLinearMap β) =
      ((C.sDiv u v2 (w1 * w2) hv (C.mov_mul w1 w2 ha hb)).stepN
          ((C.comp_ses u v1 v2 w1 w2 hv1 hv2 hv ha hb).hasRank
            (HasRank.of_equiv (C.sV u v1 w1 ha hv1).symm hd1)
            (HasRank.of_equiv (C.sV v1 v2 w2 hb hv2).symm hd2))).symm
        (φ ⊗ₜ map (d1 + d2) (C.sV u v2 (w1 * w2) (C.mov_mul w1 w2 ha hb) hv).symm.toLinearMap
          (detMulEquiv (ses_mulQ_redQ (R := R) a0 b0 (C.mov_regular w2 hb)) hd1 hd2 (α ⊗ₜ β))) := by
  have hι0 : (C.sDiv u v2 (w1 * w2) hv (C.mov_mul w1 w2 ha hb)).ι0 =
      (C.sDiv v1 v2 w2 hv2 hb).ι0 ∘ₗ (C.sDiv u v1 w1 hv1 ha).ι0 :=
    LinearMap.ext fun x => Prod.ext (show (b0 * a0) * x.1 = b0 * (a0 * x.1) by ring)
      (show (1 + C.y1 * (c1 + c2 + C.y1 * c1 * c2)) * x.2 =
        (1 + C.y1 * c2) * ((1 + C.y1 * c1) * x.2) by ring)
  have hι1 : (C.sDiv u v2 (w1 * w2) hv (C.mov_mul w1 w2 ha hb)).ι1 =
      (C.sDiv v1 v2 w2 hv2 hb).ι1 ∘ₗ (C.sDiv u v1 w1 hv1 ha).ι1 :=
    LinearMap.ext fun x => show C.ρ0 (b0 * a0) * x = C.ρ0 b0 * (C.ρ0 a0 * x) by
      rw [map_mul, mul_assoc]
  rw [← GDiv.stepN_comp _ _ _ hι0 hι1 _ _ (C.comp_ses u v1 v2 w1 w2 hv1 hv2 hv ha hb)
    (C.compκ u v1 v2 w1 w2 hv1 hv ha hb) (LinearMap.ext fun x => rfl) (fun x => rfl)
    (C.compμ u v1 v2 w1 w2 hv2 hv ha hb) (LinearMap.ext fun x => rfl) (fun x => rfl)]
  congr 2
  have := detMulEquiv_natural (ses_mulQ_redQ (R := R) a0 b0 (C.mov_regular w2 hb))
    (C.comp_ses u v1 v2 w1 w2 hv1 hv2 hv ha hb) hd1 hd2
    (HasRank.of_equiv (C.sV u v1 w1 ha hv1).symm hd1)
    (HasRank.of_equiv (C.sV v1 v2 w2 hb hv2).symm hd2)
    (C.sV u v1 w1 ha hv1).symm (C.sV u v2 (w1 * w2) (C.mov_mul w1 w2 ha hb) hv).symm
    (C.sV v1 v2 w2 hb hv2).symm
    (LinearMap.ext fun x => (C.sV u v2 (w1 * w2) (C.mov_mul w1 w2 ha hb) hv).injective (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact (congrArg (mulQ (R := R) a0 b0 (b0 * a0) ⟨1, by ring⟩)
        (LinearEquiv.apply_symm_apply (C.sV u v1 w1 ha hv1) x)).symm))
    (LinearMap.ext fun y => (C.sV v1 v2 w2 hb hv2).injective (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact (congrArg (redQ (R := R) (b0 * a0) b0 ⟨a0, by ring⟩)
        (LinearEquiv.apply_symm_apply (C.sV u v2 (w1 * w2) (C.mov_mul w1 w2 ha hb) hv) y))))
    α β
  exact this.symm

end Comp

end P1Cover


/-! ### The comparison argument on lines -/

section Lines

variable {R : Type u} [CommRing R]

lemma homCancel_tmul {Λ A B : Type u} [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (l : Λ) (a : A) :
    homCancel (Λ := Λ) A B f (l ⊗ₜ a) = l ⊗ₜ f a := by
  simp [homCancel, TensorProduct.liftAux_tmul]

variable {Λ Λ' Λw ΛV Ls Ls' Lσ : Type u} [AddCommGroup Λ] [Module R Λ] [AddCommGroup Λ']
  [Module R Λ'] [AddCommGroup Λw] [Module R Λw] [AddCommGroup ΛV] [Module R ΛV]
  [AddCommGroup Ls] [Module R Ls] [AddCommGroup Ls'] [Module R Ls'] [AddCommGroup Lσ]
  [Module R Lσ]
  (Tσ : Λ' ≃ₗ[R] Λ ⊗[R] Lσ) (Tσw : ΛV ≃ₗ[R] Λw ⊗[R] Lσ)
  (Ts : Λw ≃ₗ[R] Λ ⊗[R] Ls) (Ts' : Λw ≃ₗ[R] Λ ⊗[R] Ls')
  (Tsz : ΛV ≃ₗ[R] Λ' ⊗[R] Ls) (Tsz' : ΛV ≃ₗ[R] Λ' ⊗[R] Ls')
  (εs : Lσ ⊗[R] Ls ≃ₗ[R] Ls ⊗[R] Lσ) (εs' : Lσ ⊗[R] Ls' ≃ₗ[R] Ls' ⊗[R] Lσ)

/-- **The square argument.** If the steps along `s` (resp. `s'`) and `σ` commute up to the fixed
isomorphisms `ε_s` (resp. `ε_{s'}`), and `T_{s'} T_s⁻¹ = 1 ⊗ r` at `y`, then at `y z`,
`T_{s'} T_s⁻¹ = 1 ⊗ θ` for any `θ` with `ε_{s'}⁻¹ (r ⊗ 1) ε_s = 1 ⊗ θ`. -/
theorem square_compare (r : Ls →ₗ[R] Ls') (θ : Ls →ₗ[R] Ls')
    (hr : ∀ φ α, Ts' (Ts.symm (φ ⊗ₜ α)) = φ ⊗ₜ r α)
    (hθ : ∀ β α, εs'.symm (r.rTensor Lσ (εs (β ⊗ₜ α))) = β ⊗ₜ θ α)
    (hA : ∀ φ β α, Tsz.symm (Tσ.symm (φ ⊗ₜ β) ⊗ₜ α) =
      Tσw.symm (TensorProduct.map Ts.symm.toLinearMap LinearMap.id
        ((TensorProduct.assoc R Λ Ls Lσ).symm (φ ⊗ₜ εs (β ⊗ₜ α)))))
    (hA' : ∀ φ β α, Tsz'.symm (Tσ.symm (φ ⊗ₜ β) ⊗ₜ α) =
      Tσw.symm (TensorProduct.map Ts'.symm.toLinearMap LinearMap.id
        ((TensorProduct.assoc R Λ Ls' Lσ).symm (φ ⊗ₜ εs' (β ⊗ₜ α)))))
    (ψ : Λ') (α : Ls) : Tsz' (Tsz.symm (ψ ⊗ₜ α)) = ψ ⊗ₜ θ α := by
  obtain ⟨t, rfl⟩ := Tσ.symm.surjective ψ
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul φ β =>
    rw [hA, ← LinearEquiv.eq_symm_apply, hA']
    congr 1
    -- `Ts⁻¹(φ ⊗ a) = Ts'⁻¹(φ ⊗ r a)`
    have key : ∀ x : Ls ⊗[R] Lσ, TensorProduct.map Ts.symm.toLinearMap LinearMap.id
        ((TensorProduct.assoc R Λ Ls Lσ).symm (φ ⊗ₜ x)) =
        TensorProduct.map Ts'.symm.toLinearMap LinearMap.id
          ((TensorProduct.assoc R Λ Ls' Lσ).symm (φ ⊗ₜ r.rTensor Lσ x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul a b =>
        simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
          LinearMap.id_apply, LinearMap.rTensor_tmul]
        congr 1
        rw [LinearEquiv.eq_symm_apply, hr]
    rw [key, ← hθ, LinearEquiv.apply_symm_apply]

/-- The operator `h ↦ ε'⁻¹ (h ⊗ 1) ε`, cancelled along the invertible `Lσ`. -/
def thetaOf {Lσ Ls Ls' : Type u} [AddCommGroup Lσ] [Module R Lσ] [Module.Invertible R Lσ]
    [AddCommGroup Ls] [Module R Ls] [AddCommGroup Ls'] [Module R Ls']
    (ε : Lσ ⊗[R] Ls ≃ₗ[R] Ls ⊗[R] Lσ) (ε' : Lσ ⊗[R] Ls' ≃ₗ[R] Ls' ⊗[R] Lσ) :
    (Ls →ₗ[R] Ls') →ₗ[R] (Ls →ₗ[R] Ls') :=
  (homCancel (Λ := Lσ) Ls Ls').symm.toLinearMap ∘ₗ
    (LinearEquiv.arrowCongr ε.symm ε'.symm).toLinearMap ∘ₗ LinearMap.rTensorHom Lσ

lemma thetaOf_spec {Lσ Ls Ls' : Type u} [AddCommGroup Lσ] [Module R Lσ] [Module.Invertible R Lσ]
    [AddCommGroup Ls] [Module R Ls] [AddCommGroup Ls'] [Module R Ls']
    (ε : Lσ ⊗[R] Ls ≃ₗ[R] Ls ⊗[R] Lσ) (ε' : Lσ ⊗[R] Ls' ≃ₗ[R] Ls' ⊗[R] Lσ) (h : Ls →ₗ[R] Ls')
    (β : Lσ) (α : Ls) : ε'.symm (h.rTensor Lσ (ε (β ⊗ₜ α))) = β ⊗ₜ thetaOf ε ε' h α := by
  have e := LinearMap.congr_fun ((homCancel (Λ := Lσ) Ls Ls').apply_symm_apply
    ((LinearEquiv.arrowCongr ε.symm ε'.symm) (LinearMap.rTensorHom Lσ h))) (β ⊗ₜ α)
  rw [homCancel_tmul] at e
  exact e.symm

/-- An endomorphism of an invertible module is a scalar. -/
lemma exists_smul_of_invertible {L : Type u} [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (Θ : L →ₗ[R] L) : ∃ e : R, ∀ x, Θ x = e • x :=
  ⟨(endLineEquiv L).symm Θ, fun x => by
    conv_lhs => rw [← (endLineEquiv L).apply_symm_apply Θ]
    rfl⟩

end Lines


/-! ### Frame steps -/

/-- `⋀ᵈ e` as a linear equivalence (no finiteness needed). -/
def extE {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (d : ℕ) (e : M ≃ₗ[R] N) : ⋀[R]^d M ≃ₗ[R] ⋀[R]^d N :=
  LinearEquiv.ofLinear (exteriorPower.map d e.toLinearMap) (exteriorPower.map d e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

lemma extE_symm_apply {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (d : ℕ) (e : M ≃ₗ[R] N) (x : ⋀[R]^d N) :
    (extE d e).symm x = map d e.symm.toLinearMap x := rfl

lemma extE_apply {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (d : ℕ) (e : M ≃ₗ[R] N) (x : ⋀[R]^d M) :
    extE d e x = map d e.toLinearMap x := rfl

namespace GDiv

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B B' : CBun R A0 A1}

/-- `stepN` with a different rank numeral. -/
lemma stepN_cast (G : GDiv B B') [Module.Finite R G.V] [Module.Projective R G.V] {v v' : ℕ}
    (hV : HasRank (R := R) G.V v) (hV' : HasRank (R := R) G.V v') (e : v = v') (φ : B.lam)
    (x : ⋀[R]^v G.V) :
    (G.stepN hV').symm (φ ⊗ₜ castExt e x) = (G.stepN hV).symm (φ ⊗ₜ x) := by
  subst e
  have : castExt (rfl : v = v) x = x := Subtype.ext rfl
  rw [this]

end GDiv

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

section Frame

/-! ### Moving sections as data, and their frame steps -/

/-- The quotient by a moving section is finitely presented. -/
lemma quot_fp (w : C.A01ˣ) {s0 : C.A0} {c : C.A1} (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) :
    Module.FinitePresentation R (C.A0 ⧸ Ideal.span {s0}) := by
  have h1 : (w : C.A01) = ((1 : C.A01ˣ) : C.A01) * w := by rw [Units.val_one, one_mul]
  exact Module.FinitePresentation.of_equiv (C.sV 1 w w hs h1)

/-- The quotient by a moving section is projective. -/
lemma quot_projective (w : C.A01ˣ) {s0 : C.A0} {c : C.A1}
    (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) :
    Module.Projective R (C.A0 ⧸ Ideal.span {s0}) := by
  haveI := C.quot_fp w hs
  haveI := C.flat_quot_s0 w hs
  exact Module.Flat.projective_of_finitePresentation

/-- **A moving section** `s = (s₀, 1 + y c)` of `L_w` (`ρ₀ s₀ = w ρ₁(1 + y c)`), with the rank
`d = deg div(s)` of `A₀/s₀`. -/
structure MovSec (w : C.A01ˣ) where
  s0 : C.A0
  c : C.A1
  hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)
  d : ℕ
  hd : HasRank (R := R) (C.A0 ⧸ Ideal.span {s0}) d

variable {C}

instance {w : C.A01ˣ} (σ : C.MovSec w) : Module.FinitePresentation R (C.A0 ⧸ Ideal.span {σ.s0}) :=
  C.quot_fp w σ.hs

instance {w : C.A01ˣ} (σ : C.MovSec w) : Module.Projective R (C.A0 ⧸ Ideal.span {σ.s0}) :=
  C.quot_projective w σ.hs

variable (C) in
/-- A moving section from its equation (the rank is read off on the connected base). -/
def MovSec.ofEq (w : C.A01ˣ) {s0 : C.A0} {c : C.A1} (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) :
    C.MovSec w :=
  haveI := C.quot_fp w hs
  haveI := C.quot_projective w hs
  ⟨s0, c, hs, (hasRank_of_preconnected (R := R) (C.A0 ⧸ Ideal.span {s0})).choose,
    (hasRank_of_preconnected (R := R) (C.A0 ⧸ Ideal.span {s0})).choose_spec⟩

/-- `det Γ(div s, 𝒪) = det(A₀/s₀)`, a line. -/
abbrev MovSec.Δ {w : C.A01ˣ} (σ : C.MovSec w) : Type u := ⋀[R]^σ.d (C.A0 ⧸ Ideal.span {σ.s0})

instance {w : C.A01ˣ} (σ : C.MovSec w) : Module.Invertible R σ.Δ :=
  invertible_of_hasRank_one (hasRank_det _ σ.hd)

/-- The normalized step along a moving section, `λ(L_v) ≃ λ(L_y) ⊗ det(div s)`, before the
chart frame. -/
def fstep0 {w : C.A01ˣ} (σ : C.MovSec w) (y v : C.A01ˣ) (hv : (v : C.A01) = y * w) :
    (C.L v).lam ≃ₗ[R] (C.L y).lam ⊗[R] ⋀[R]^σ.d (C.sDiv y v w hv σ.hs).V :=
  (C.sDiv y v w hv σ.hs).stepN (HasRank.of_equiv (C.sV y v w σ.hs hv).symm σ.hd)

/-- The chart frame on `det Γ(div s, L_y)`. -/
def fframe {w : C.A01ˣ} (σ : C.MovSec w) (y v : C.A01ˣ) (hv : (v : C.A01) = y * w) :
    ⋀[R]^σ.d (C.sDiv y v w hv σ.hs).V ≃ₗ[R] σ.Δ :=
  extE σ.d (C.sV y v w σ.hs hv)

/-- **The frame step along a moving section `s` of `L_w`**: `λ(L_v) ≃ λ(L_y) ⊗ det(A₀/s₀)` for
`v = y w` (the normalized step `stepN` followed by the chart-`0` frame). -/
def fstep {w : C.A01ˣ} (σ : C.MovSec w) (y v : C.A01ˣ) (hv : (v : C.A01) = y * w) :
    (C.L v).lam ≃ₗ[R] (C.L y).lam ⊗[R] σ.Δ :=
  (fstep0 σ y v hv).trans (TensorProduct.congr (LinearEquiv.refl R _) (fframe σ y v hv))

lemma fframe_symm_apply {w : C.A01ˣ} (σ : C.MovSec w) (y v : C.A01ˣ) (hv : (v : C.A01) = y * w)
    (α : σ.Δ) : (fframe σ y v hv).symm α = map σ.d (C.sV y v w σ.hs hv).symm.toLinearMap α := rfl

lemma fstep0_eq {w : C.A01ˣ} (σ : C.MovSec w) (y v : C.A01ˣ) (hv : (v : C.A01) = y * w) :
    fstep0 σ y v hv =
      (C.sDiv y v w hv σ.hs).stepN (HasRank.of_equiv (C.sV y v w σ.hs hv).symm σ.hd) := rfl

lemma fstep_symm_tmul {w : C.A01ˣ} (σ : C.MovSec w) (y v : C.A01ˣ) (hv : (v : C.A01) = y * w)
    (φ : (C.L y).lam) (α : σ.Δ) :
    (fstep σ y v hv).symm (φ ⊗ₜ α) =
      ((C.sDiv y v w hv σ.hs).stepN (HasRank.of_equiv (C.sV y v w σ.hs hv).symm σ.hd)).symm
        (φ ⊗ₜ map σ.d (C.sV y v w σ.hs hv).symm.toLinearMap α) := by
  rw [fstep, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  have h : (TensorProduct.congr (LinearEquiv.refl R (C.L y).lam) (fframe σ y v hv)).symm
      (φ ⊗ₜ[R] α) = φ ⊗ₜ (fframe σ y v hv).symm α := TensorProduct.congr_symm_tmul _ _ _ _
  rw [h]
  exact congrArg (fun t => (fstep0 σ y v hv).symm (φ ⊗ₜ t)) (fframe_symm_apply σ y v hv α)


/-- **The product of moving sections** (`s₀ = τ₀ σ₀`, `c = c_σ + c_τ + y c_σ c_τ`). -/
def MovSec.mul {w1 w2 : C.A01ˣ} (σ : C.MovSec w1) (τ : C.MovSec w2) : C.MovSec (w1 * w2) where
  s0 := τ.s0 * σ.s0
  c := σ.c + τ.c + C.y1 * σ.c * τ.c
  hs := C.mov_mul w1 w2 σ.hs τ.hs
  d := σ.d + τ.d
  hd := (ses_mulQ_redQ (R := R) σ.s0 τ.s0 (C.mov_regular w2 τ.hs)).hasRank σ.hd τ.hd

/-- `det(A₀/σ₀) ⊗ det(A₀/τ₀) ≃ det(A₀/τ₀σ₀)`, from `0 → A₀/σ₀ →(τ₀·) A₀/τ₀σ₀ → A₀/τ₀ → 0`. -/
def mulΔ {w1 w2 : C.A01ˣ} (σ : C.MovSec w1) (τ : C.MovSec w2) : σ.Δ ⊗[R] τ.Δ ≃ₗ[R] (σ.mul τ).Δ :=
  detMulEquiv (ses_mulQ_redQ (R := R) σ.s0 τ.s0 (C.mov_regular w2 τ.hs)) σ.hd τ.hd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **Composition of frame steps**: the step along `σ` then the step along `τ` is the step along
the product `σ τ`, through `mulΔ`. -/
theorem fstep_comp {w1 w2 : C.A01ˣ} (σ : C.MovSec w1) (τ : C.MovSec w2) (y v1 v : C.A01ˣ)
    (hv1 : (v1 : C.A01) = y * w1) (hv2 : (v : C.A01) = v1 * w2) (hv : (v : C.A01) = y * ↑(w1 * w2))
    (φ : (C.L y).lam) (α : σ.Δ) (β : τ.Δ) :
    (fstep (σ.mul τ) y v hv).symm (φ ⊗ₜ mulΔ σ τ (α ⊗ₜ β)) =
      (fstep τ v1 v hv2).symm ((fstep σ y v1 hv1).symm (φ ⊗ₜ α) ⊗ₜ β) := by
  have e1 := fstep_symm_tmul σ y v1 hv1 φ α
  have e2 := fstep_symm_tmul τ v1 v hv2 ((fstep σ y v1 hv1).symm (φ ⊗ₜ α)) β
  have e3 := fstep_symm_tmul (σ.mul τ) y v hv φ (mulΔ σ τ (α ⊗ₜ β))
  refine e3.trans (Eq.trans ?_ e2.symm)
  refine Eq.trans ?_ (congrArg (fun X => ((C.sDiv v1 v w2 hv2 τ.hs).stepN
    (HasRank.of_equiv (C.sV v1 v w2 τ.hs hv2).symm τ.hd)).symm
      (X ⊗ₜ map τ.d (C.sV v1 v w2 τ.hs hv2).symm.toLinearMap β)) e1).symm
  exact (C.sDiv_stepN_comp y v1 v w1 w2 hv1 hv2 hv σ.hs τ.hs σ.hd τ.hd φ α β).symm

/-- Transport between the divisor lines of two moving sections with the same `s₀` and rank. -/
def movCast {W W' : C.A01ˣ} (σ : C.MovSec W) (σ' : C.MovSec W') (hS : σ'.s0 = σ.s0)
    (hd : σ.d = σ'.d) : σ.Δ ≃ₗ[R] σ'.Δ :=
  (extE σ.d (Ideal.quotientEquivAlgOfEq R (by rw [hS])).toLinearEquiv).trans (castExt hd)

set_option maxRecDepth 8000 in
/-- **Congruence of frame steps** in the moving-section data. -/
theorem fstep_congr {W W' : C.A01ˣ} (σ : C.MovSec W) (σ' : C.MovSec W') (hW : W' = W)
    (hS : σ'.s0 = σ.s0) (hc : σ'.c = σ.c) (hd : σ.d = σ'.d) (y v : C.A01ˣ)
    (hv : (v : C.A01) = y * W) (hv' : (v : C.A01) = y * W') (φ : (C.L y).lam) (x : σ.Δ) :
    (fstep σ' y v hv').symm (φ ⊗ₜ movCast σ σ' hS hd x) = (fstep σ y v hv).symm (φ ⊗ₜ x) := by
  obtain ⟨s0, c, hs, d, hd0⟩ := σ
  obtain ⟨s0', c', hs', d', hd0'⟩ := σ'
  dsimp only at hS hc hd
  subst hW hS hc hd
  have hx : movCast (C := C) ⟨s0', c', hs, d, hd0⟩ ⟨s0', c', hs', d, hd0'⟩ rfl rfl x = x := by
    rw [movCast, LinearEquiv.trans_apply, extE_apply]
    have key : (Ideal.quotientEquivAlgOfEq R
        (rfl : Ideal.span {s0'} = Ideal.span {s0'})).toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext fun z => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact Ideal.quotientEquivAlgOfEq_mk (R₁ := R) (I := Ideal.span {s0'}) rfl z
    rw [key, exteriorPower.map_id, LinearMap.id_apply]
    rfl
  rw [hx]

/-- **The commutation constant** `ε_{σ,ξ} : det(σ) ⊗ det(ξ) ≃ det(ξ) ⊗ det(σ)`, from the two
filtrations of `A₀/σ₀ξ₀`; it does not involve the bundle. -/
def commΔ {z u : C.A01ˣ} (σ : C.MovSec z) (ξ : C.MovSec u) : σ.Δ ⊗[R] ξ.Δ ≃ₗ[R] ξ.Δ ⊗[R] σ.Δ :=
  (mulΔ σ ξ).trans ((movCast (σ.mul ξ) (ξ.mul σ) (show σ.s0 * ξ.s0 = ξ.s0 * σ.s0 from mul_comm _ _)
    (show σ.d + ξ.d = ξ.d + σ.d from add_comm _ _)).trans (mulΔ ξ σ).symm)

lemma val_yzu (y z u : C.A01ˣ) : (((y * z) * u : C.A01ˣ) : C.A01) = ↑(y * u) * ↑z := by
  simp only [Units.val_mul]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **Steps along two moving sections commute** up to the bundle-independent constant
`commΔ`: going down `σ` then `ξ` equals going down `ξ` then `σ`, followed by `ε_{σ,ξ}`. -/
theorem fstep_commute {z u : C.A01ˣ} (σ : C.MovSec z) (ξ : C.MovSec u) (y : C.A01ˣ)
    (φ : (C.L y).lam) (β : σ.Δ) (α : ξ.Δ) :
    (fstep ξ (y * z) ((y * z) * u) (Units.val_mul _ _)).symm
        ((fstep σ y (y * z) (Units.val_mul _ _)).symm (φ ⊗ₜ β) ⊗ₜ α) =
      (fstep σ (y * u) ((y * z) * u) (C.val_yzu y z u)).symm
        (TensorProduct.map (fstep ξ y (y * u) (Units.val_mul _ _)).symm.toLinearMap LinearMap.id
          ((TensorProduct.assoc R _ _ _).symm (φ ⊗ₜ commΔ σ ξ (β ⊗ₜ α)))) := by
  have hvA : (((y * z) * u : C.A01ˣ) : C.A01) = ↑y * ↑(z * u) := by
    simp only [Units.val_mul]; ring
  have hvB : (((y * z) * u : C.A01ˣ) : C.A01) = ↑y * ↑(u * z) := by
    simp only [Units.val_mul]; ring
  refine (fstep_comp σ ξ y (y * z) ((y * z) * u) (Units.val_mul _ _) (Units.val_mul _ _) hvA φ β
    α).symm.trans ?_
  have hR : ∀ X : ξ.Δ ⊗[R] σ.Δ, (fstep σ (y * u) ((y * z) * u) (C.val_yzu y z u)).symm
      (TensorProduct.map (fstep ξ y (y * u) (Units.val_mul _ _)).symm.toLinearMap LinearMap.id
        ((TensorProduct.assoc R _ _ _).symm (φ ⊗ₜ X))) =
      (fstep (ξ.mul σ) y ((y * z) * u) hvB).symm (φ ⊗ₜ mulΔ ξ σ X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul a b =>
      exact (fstep_comp ξ σ y (y * u) ((y * z) * u) (Units.val_mul _ _) (C.val_yzu y z u) hvB φ a
        b).symm
  refine Eq.trans ?_ (hR _).symm
  have hX : mulΔ ξ σ (commΔ σ ξ (β ⊗ₜ α)) = movCast (σ.mul ξ) (ξ.mul σ)
      (show σ.s0 * ξ.s0 = ξ.s0 * σ.s0 from mul_comm _ _)
      (show σ.d + ξ.d = ξ.d + σ.d from add_comm _ _) (mulΔ σ ξ (β ⊗ₜ α)) := by
    simp only [commΔ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (congrArg (fun X => (fstep (ξ.mul σ) y ((y * z) * u) hvB).symm (φ ⊗ₜ X))
    hX).symm
  exact (fstep_congr (σ.mul ξ) (ξ.mul σ) (mul_comm u z)
    (show σ.s0 * ξ.s0 = ξ.s0 * σ.s0 from mul_comm _ _)
    (show ξ.c + σ.c + C.y1 * ξ.c * σ.c = σ.c + ξ.c + C.y1 * σ.c * ξ.c by ring)
    (show σ.d + ξ.d = ξ.d + σ.d from add_comm _ _) y ((y * z) * u) hvA hvB φ _).symm

end Frame

/-! ### Two moving sections of one bundle differ by a character -/

lemma homCancel_inj {Λ A B : Type u} [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f g : A →ₗ[R] B)
    (h : ∀ (l : Λ) (a : A), l ⊗ₜ[R] f a = l ⊗ₜ[R] g a) : f = g :=
  (homCancel (Λ := Λ) A B).injective
    (TensorProduct.ext' fun l a => by rw [homCancel_tmul, homCancel_tmul, h])

lemma endLineEquiv_apply' {L : Type u} [AddCommGroup L] [Module R L] [Module.Invertible R L]
    (c : R) : endLineEquiv L c = c • LinearMap.id :=
  LinearMap.ext fun _ => rfl

section Ratio

variable {C} {u : C.A01ˣ} (ξ ξ' : C.MovSec u)

/-- `r_y : det(ξ) → det(ξ')` with `T_{ξ'} T_ξ⁻¹ = 1 ⊗ r_y` on `λ(L_y) ⊗ det(ξ)`. -/
def ratio (y : C.A01ˣ) : ξ.Δ →ₗ[R] ξ'.Δ :=
  (homCancel (Λ := (C.L y).lam) ξ.Δ ξ'.Δ).symm
    ((fstep ξ' y (y * u) (Units.val_mul _ _)).toLinearMap ∘ₗ
      (fstep ξ y (y * u) (Units.val_mul _ _)).symm.toLinearMap)

set_option maxRecDepth 8000 in
lemma ratio_spec (y : C.A01ˣ) (φ : (C.L y).lam) (α : ξ.Δ) :
    fstep ξ' y (y * u) (Units.val_mul _ _) ((fstep ξ y (y * u) (Units.val_mul _ _)).symm (φ ⊗ₜ α)) =
      φ ⊗ₜ ratio ξ ξ' y α := by
  have h := LinearMap.congr_fun ((homCancel (Λ := (C.L y).lam) ξ.Δ ξ'.Δ).apply_symm_apply
    ((fstep ξ' y (y * u) (Units.val_mul _ _)).toLinearMap ∘ₗ
      (fstep ξ y (y * u) (Units.val_mul _ _)).symm.toLinearMap)) (φ ⊗ₜ α)
  rw [homCancel_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe] at h
  exact h.symm

lemma ratio_inv (y : C.A01ˣ) : ratio ξ' ξ y ∘ₗ ratio ξ ξ' y = LinearMap.id :=
  homCancel_inj (Λ := (C.L y).lam) _ _ fun φ α => by
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← ratio_spec ξ' ξ y φ, ← ratio_spec ξ ξ' y φ,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

/-- The bundle-independent operator `h ↦ ε_{ξ'}⁻¹ (h ⊗ 1) ε_ξ` (cancelled along `det σ`). -/
def ratioΘ {z : C.A01ˣ} (σ : C.MovSec z) : (ξ.Δ →ₗ[R] ξ'.Δ) →ₗ[R] (ξ.Δ →ₗ[R] ξ'.Δ) :=
  thetaOf (commΔ σ ξ) (commΔ σ ξ')

lemma ratioΘ_spec {z : C.A01ˣ} (σ : C.MovSec z) (h : ξ.Δ →ₗ[R] ξ'.Δ) (β : σ.Δ) (α : ξ.Δ) :
    (commΔ σ ξ').symm (h.rTensor σ.Δ (commΔ σ ξ (β ⊗ₜ α))) = β ⊗ₜ ratioΘ ξ ξ' σ h α :=
  thetaOf_spec (commΔ σ ξ) (commΔ σ ξ') h β α

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The square argument on the cover**: `r_{y z} = Θ_σ(r_y)` for a moving section `σ` of
`L_z`. -/
theorem ratio_mul_eq {z : C.A01ˣ} (σ : C.MovSec z) (y : C.A01ˣ) :
    ratio ξ ξ' (y * z) = ratioΘ ξ ξ' σ (ratio ξ ξ' y) := by
  apply homCancel_inj (Λ := (C.L (y * z)).lam)
  intro ψ α
  rw [← ratio_spec]
  exact square_compare (fstep σ y (y * z) (Units.val_mul _ _))
    (fstep σ (y * u) ((y * z) * u) (C.val_yzu y z u)) (fstep ξ y (y * u) (Units.val_mul _ _))
    (fstep ξ' y (y * u) (Units.val_mul _ _)) (fstep ξ (y * z) ((y * z) * u) (Units.val_mul _ _))
    (fstep ξ' (y * z) ((y * z) * u) (Units.val_mul _ _)) (commΔ σ ξ) (commΔ σ ξ')
    (ratio ξ ξ' y) (ratioΘ ξ ξ' σ (ratio ξ ξ' y)) (ratio_spec ξ ξ' y)
    (ratioΘ_spec ξ ξ' σ (ratio ξ ξ' y)) (fstep_commute σ ξ y) (fstep_commute σ ξ' y) ψ α

/-- `r_{y z} = e_σ · r_y` for one scalar `e_σ` and all `y`. -/
theorem ratio_mul {z : C.A01ˣ} (σ : C.MovSec z) :
    ∃ e : R, ∀ y, ratio ξ ξ' (y * z) = e • ratio ξ ξ' y := by
  haveI : Module.Invertible R (ξ.Δ →ₗ[R] ξ'.Δ) := invertible_hom _ _
  obtain ⟨e, he⟩ := exists_smul_of_invertible (L := ξ.Δ →ₗ[R] ξ'.Δ) (ratioΘ ξ ξ' σ)
  exact ⟨e, fun y => (ratio_mul_eq ξ ξ' σ y).trans (he _)⟩

/-- **The comparison character** `χ(y)`, defined by `r_y = χ(y) r_1`. -/
def chi (y : C.A01ˣ) : R := (endLineEquiv ξ.Δ).symm (ratio ξ' ξ 1 ∘ₗ ratio ξ ξ' y)

lemma comp_ratio_eq (y : C.A01ˣ) : ratio ξ' ξ 1 ∘ₗ ratio ξ ξ' y = chi ξ ξ' y • LinearMap.id := by
  rw [← endLineEquiv_apply', chi, LinearEquiv.apply_symm_apply]

lemma ratio_eq_chi (y : C.A01ˣ) : ratio ξ ξ' y = chi ξ ξ' y • ratio ξ ξ' 1 := by
  calc ratio ξ ξ' y = (ratio ξ ξ' 1 ∘ₗ ratio ξ' ξ 1) ∘ₗ ratio ξ ξ' y := by
        rw [ratio_inv ξ' ξ 1, LinearMap.id_comp]
    _ = ratio ξ ξ' 1 ∘ₗ (ratio ξ' ξ 1 ∘ₗ ratio ξ ξ' y) := LinearMap.comp_assoc _ _ _
    _ = chi ξ ξ' y • ratio ξ ξ' 1 := by
        rw [comp_ratio_eq, LinearMap.comp_smul, LinearMap.comp_id]

lemma chi_one : chi ξ ξ' 1 = 1 := by
  apply (endLineEquiv ξ.Δ).injective
  rw [endLineEquiv_apply', endLineEquiv_apply', ← comp_ratio_eq, ratio_inv, one_smul]

lemma chi_mul_of_mov {z : C.A01ˣ} (σ : C.MovSec z) (y : C.A01ˣ) :
    chi ξ ξ' (y * z) = chi ξ ξ' y * chi ξ ξ' z := by
  obtain ⟨e, he⟩ := ratio_mul ξ ξ' σ
  have hyz : ∀ y, chi ξ ξ' (y * z) = e * chi ξ ξ' y := fun y => by
    apply (endLineEquiv ξ.Δ).injective
    rw [endLineEquiv_apply', endLineEquiv_apply', ← comp_ratio_eq, he, LinearMap.comp_smul,
      comp_ratio_eq, smul_smul]
  have hz := hyz 1
  rw [one_mul, chi_one, mul_one] at hz
  rw [hyz, hz, mul_comm]

/-- The denominator section `e_n = (x₀ⁿ, 1)` of `L_{xⁿ}`. -/
def eSec (n : ℕ) : C.MovSec (C.xU ^ n) :=
  MovSec.ofEq C (C.xU ^ n) (s0 := C.x0 ^ n) (c := 0) (by
    rw [mul_zero, add_zero, map_one, mul_one, map_pow, Units.val_pow_eq_pow_val]; rfl)

/-- **`χ` is a character** of `A₀₁ˣ` (all transition functions, not only those with moving
sections): the reciprocity law behind the canonicity of `⟨ , ⟩`. -/
theorem chi_mul (a b : C.A01ˣ) : chi ξ ξ' (a * b) = chi ξ ξ' a * chi ξ ξ' b := by
  obtain ⟨N, hN⟩ := C.exists_section b
  obtain ⟨s0, c, hs⟩ := hN (N + 1) (by omega)
  have hw : C.ρ0 s0 = ↑(b * C.xU ^ (N + 1)) * C.ρ1 (1 + C.y1 * c) := by
    rw [hs, Units.val_mul, Units.val_pow_eq_pow_val]; rfl
  have h1 := chi_mul_of_mov ξ ξ' (C.eSec (N + 1)) (a * b)
  have h2 := chi_mul_of_mov ξ ξ' (MovSec.ofEq C _ hw) a
  have h3 := chi_mul_of_mov ξ ξ' (C.eSec (N + 1)) b
  have h4 := chi_mul_of_mov ξ ξ' (C.eSec (N + 1)) (C.xU ^ (N + 1))⁻¹
  rw [inv_mul_cancel, chi_one] at h4
  rw [mul_assoc, h2, h3] at h1
  linear_combination (chi ξ ξ' (C.xU ^ (N + 1))⁻¹) * h1.symm +
    (chi ξ ξ' (a * b) - chi ξ ξ' a * chi ξ ξ' b) * h4

/-- **Reciprocity for frame steps (D3d-2c)**: for two moving sections `ξ`, `ξ'` of the same
`L_u`, `T_{ξ'} T_ξ⁻¹ = χ(y) · (1 ⊗ ρ)` on `λ(L_y) ⊗ det(ξ)` for **every** `y`, with one fixed
`ρ : det(ξ) → det(ξ')` and a character `χ` of `A₀₁ˣ` (`χ(1) = 1`). -/
theorem reciprocity (y : C.A01ˣ) (φ : (C.L y).lam) (α : ξ.Δ) :
    fstep ξ' y (y * u) (Units.val_mul _ _) ((fstep ξ y (y * u) (Units.val_mul _ _)).symm (φ ⊗ₜ α)) =
      chi ξ ξ' y • (φ ⊗ₜ ratio ξ ξ' 1 α) := by
  rw [ratio_spec, ratio_eq_chi, LinearMap.smul_apply, tmul_smul]

end Ratio

/-- **Congruence of moving-section steps** in the data `(W, S₀, c)`, in chart frames. -/
lemma sDiv_frame_congr (y v : C.A01ˣ) {W W' : C.A01ˣ} (hW : W' = W) {S S' : C.A0} (hS : S' = S)
    {c c' : C.A1} (hc : c' = c) (hv : (v : C.A01) = y * W) (hv' : (v : C.A01) = y * W')
    (hs : C.ρ0 S = ↑W * C.ρ1 (1 + C.y1 * c)) (hs' : C.ρ0 S' = ↑W' * C.ρ1 (1 + C.y1 * c'))
    {d : ℕ} [Module.Finite R (C.A0 ⧸ Ideal.span {S})] [Module.Projective R (C.A0 ⧸ Ideal.span {S})]
    [Module.Finite R (C.A0 ⧸ Ideal.span {S'})] [Module.Projective R (C.A0 ⧸ Ideal.span {S'})]
    (hd : HasRank (R := R) (C.A0 ⧸ Ideal.span {S}) d)
    (hd' : HasRank (R := R) (C.A0 ⧸ Ideal.span {S'}) d) (φ : (C.L y).lam)
    (x : ⋀[R]^d (C.A0 ⧸ Ideal.span {S})) :
    ((C.sDiv y v W' hv' hs').stepN (HasRank.of_equiv (C.sV y v W' hs' hv').symm hd')).symm
        (φ ⊗ₜ map d (C.sV y v W' hs' hv').symm.toLinearMap
          (map d (Ideal.quotientEquivAlgOfEq R (by rw [hS])).toLinearMap x)) =
      ((C.sDiv y v W hv hs).stepN (HasRank.of_equiv (C.sV y v W hs hv).symm hd)).symm
        (φ ⊗ₜ map d (C.sV y v W hs hv).symm.toLinearMap x) := by
  subst hW hS hc
  have key : (Ideal.quotientEquivAlgOfEq R (rfl : Ideal.span {S'} = Ideal.span {S'})).toLinearMap =
      LinearMap.id := LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.quotientEquivAlgOfEq_mk (R₁ := R) (I := Ideal.span {S'}) rfl x
  have hx : map d (Ideal.quotientEquivAlgOfEq R
      (rfl : Ideal.span {S'} = Ideal.span {S'})).toLinearMap x = x := by
    rw [key, exteriorPower.map_id]; rfl
  rw [hx]

end P1Cover

end ArithCoh.Deligne
