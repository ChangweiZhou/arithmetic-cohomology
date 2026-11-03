import RequestProject.Deligne.CanonicalPairing

/-!
# The degree of a line bundle on a `P1Cover` (worker H, 3a)

* `model_euler_eq`: **the Euler characteristic of a perfect model is model-independent** (two
  perfect models of one two-term complex are related by a lift, D1c `IsLift.exists`, which is a
  quasi-isomorphism, and `IsQIso.euler`).
* `CBun.eulerChar B = p₀ − n`, the Euler characteristic of `B`'s window model;
  `eulerChar_eq_of_model`: it is computed by any perfect model of the Čech complex.
* `GDiv.eulerChar_step`: a divisor step raises `χ` by `rk Γ(D, B|_D)`.
* On a `P1Cover` (connected base): **`degL u := χ(L_u) − χ(𝒪)`**;
  `degL_mul_mov` (`deg(L_y L_w) = deg L_y + deg div σ`), `degL_mov`, **`degL_mul`**
  (`deg(ab) = deg a + deg b`, through a presentation `L_b = 𝒪(div ξ − div eₙ)`), `degL_inv`,
  `degL_zpow`.
* `quotX`: `A₀/(x₀) ≃ R^d`; `eSec_one_d`; **`degL_xU_zpow`**: `deg L_{xᵏ} = k·d` for `k ∈ ℤ`
  (D4d-1's convention `L_{u xⁿ} = L_u(nE)`, `E = π^*∞` of degree `d`); `degL_self`: on `ℙ¹_R`
  (`P1Cover.self`), `deg L_{xᵏ} = k`.

All general (every `P1Cover`, connected nontrivial base, chart-trivial `L_u`).
-/

noncomputable section
open TensorProduct Module Polynomial
universe u

namespace ArithCoh.Deligne

section Euler
variable {R : Type u} [CommRing R] [Nontrivial R]
  {P0 P1 Q0 Q1 C0 C1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1}
  {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1} {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1}
  {p0 p1 q0 q1 : ℕ}

/-- **The Euler characteristic of a perfect model does not depend on the model**: two perfect
models `P → C`, `Q → C` of the same two-term complex have `p₀ − p₁ = q₀ − q₁`. -/
theorem model_euler_eq (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) : (p0 : ℤ) - p1 = (q0 : ℤ) - q1 := by
  obtain ⟨g0, g1, hl⟩ := IsLift.exists hu hv
  have := (hl.isQIso hu hv).euler hP0 hP1 hQ0 hQ1
  omega

end Euler

namespace CBun
variable {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1]
  [Algebra R A1]

/-- **`χ(B) = rk H⁰ − rk H¹`**, the Euler characteristic of `B`'s perfect model `P⁰ → Rⁿ`. -/
def eulerChar (B : CBun R A0 A1) : ℤ := (B.p0 : ℤ) - B.n

variable [Nontrivial R]

/-- `χ(B)` is computed by **any** perfect model of the Čech complex of `B`. -/
theorem eulerChar_eq_of_model (B : CBun R A0 A1) {Q0 Q1 : Type u} [AddCommGroup Q0] [Module R Q0]
    [AddCommGroup Q1] [Module R Q1] [Module.Finite R Q0] [Module.Projective R Q0]
    [Module.Finite R Q1] [Module.Projective R Q1] {d' : Q0 →ₗ[R] Q1} {v0 : Q0 →ₗ[R] B.M0 × B.M1}
    {v1 : Q1 →ₗ[R] B.M01} (hv : IsQIso d' (cech2 B.r0 B.r1) v0 v1) {q0 q1 : ℕ}
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1) :
    B.eulerChar = (q0 : ℤ) - q1 :=
  model_euler_eq B.model hv B.hP0 (hasRank_of_basis (Pi.basisFun R _)) hQ0 hQ1

end CBun

namespace GDiv
variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V]
  [Module.Projective R G.V]

/-- **A divisor step raises `χ` by the rank of `Γ(D, B|_D)`**: `χ(B) = χ(B') + rk V`. -/
theorem eulerChar_step {v : ℕ} (hV : HasRank (R := R) G.V v) :
    B.eulerChar = B'.eulerChar + v := by
  let eT := fpEquiv B'.model
  haveI : Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) B'.u1) := Module.Finite.equiv eT
  haveI : Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) B'.u1) := Module.Projective.of_equiv eT
  have hA0 : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) B'.u1) B'.p0 := HasRank.of_equiv eT B'.hP0
  have hses := G.m_ses
  haveI := hses.finite
  haveI := hses.projective
  have hB := hses.hasRank hA0 hV
  rw [B.eulerChar_eq_of_model (fp_isQIso (cech2 B.r0 B.r1) G.f G.hf) hB
    (hasRank_of_basis (Pi.basisFun R _)), CBun.eulerChar]
  push_cast; ring

end GDiv

end ArithCoh.Deligne

namespace ArithCoh.Deligne.P1Cover
variable {R : Type u} [CommRing R] (C : P1Cover R)

/-- Reduction modulo `x`: `A₀ → R^d`, the constant coefficients in the coordinates `e₀`. -/
def modX : C.A0 →ₗ[R] (Fin C.d → R) :=
  (LinearMap.pi fun i => Polynomial.lcoeff R 0 ∘ₗ LinearMap.proj i) ∘ₗ C.e0.toLinearMap

lemma modX_apply (a : C.A0) (i : Fin C.d) : C.modX a i = (C.e0 a i).coeff 0 := rfl

lemma modX_surjective : Function.Surjective C.modX := fun v =>
  ⟨C.e0.symm fun i => Polynomial.C (v i), funext fun i => by
    rw [modX_apply, LinearEquiv.apply_symm_apply, coeff_C_zero]⟩

lemma ker_modX : LinearMap.ker C.modX = (Ideal.span {C.x0 ^ 1}).restrictScalars R := by
  ext a
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, pow_one, Ideal.mem_span_singleton']
  constructor
  · intro h
    refine ⟨C.e0.symm fun i => (C.e0 a i).divX, C.e0.injective ?_⟩
    rw [mul_comm, C.he0, LinearEquiv.apply_symm_apply]
    funext i
    have hi := congrFun h i
    rw [modX_apply] at hi
    rw [Pi.smul_apply, smul_eq_mul]
    have := X_mul_divX_add (C.e0 a i)
    rw [hi, Pi.zero_apply, map_zero, add_zero] at this
    exact this
  · rintro ⟨b, rfl⟩
    funext i
    rw [modX_apply, mul_comm, C.he0, Pi.smul_apply, smul_eq_mul, coeff_X_mul_zero]
    rfl

/-- `𝒪_E = A₀/(x₀) ≃ R^d`: the fibre of `π` over `x = 0` is free of rank `d`. -/
def quotX : (C.A0 ⧸ Ideal.span {C.x0 ^ 1}) ≃ₗ[R] (Fin C.d → R) :=
  (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {C.x0 ^ 1})).symm.trans
    ((Submodule.quotEquivOfEq _ _ C.ker_modX.symm).trans
      (C.modX.quotKerEquivOfSurjective C.modX_surjective))

end ArithCoh.Deligne.P1Cover

namespace ArithCoh.Deligne.P1Cover
variable {R : Type u} [CommRing R] {C : P1Cover R} [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

variable (C) in
/-- **The degree of `L_u`**: `deg L_u = χ(L_u) − χ(𝒪)`. -/
def degL (u : C.A01ˣ) : ℤ := (C.L u).eulerChar - (C.L 1).eulerChar

theorem eulerChar_mov {w : C.A01ˣ} (σ : C.MovSec w) (y : C.A01ˣ) :
    (C.L (y * w)).eulerChar = (C.L y).eulerChar + σ.d :=
  (C.sDiv y (y * w) w (Units.val_mul _ _) σ.hs).eulerChar_step
    (HasRank.of_equiv (C.sV y (y * w) w σ.hs (Units.val_mul _ _)).symm σ.hd)

variable (C) in
theorem degL_one : C.degL 1 = 0 := sub_self _

/-- **`deg(L_y ⊗ L_w) = deg L_y + deg(div σ)`** for a moving section `σ` of `L_w`. -/
theorem degL_mul_mov {w : C.A01ˣ} (σ : C.MovSec w) (y : C.A01ˣ) :
    C.degL (y * w) = C.degL y + σ.d := by
  rw [degL, degL, eulerChar_mov σ y]; ring

/-- `deg L_w = deg(div σ) = rk Γ(div σ, 𝒪)` for a moving section `σ` of `L_w`. -/
theorem degL_mov {w : C.A01ˣ} (σ : C.MovSec w) : C.degL w = σ.d := by
  have h := degL_mul_mov σ 1
  rwa [one_mul, degL_one, zero_add] at h

/-- **Additivity of the degree**: `deg(L_a ⊗ L_b) = deg L_a + deg L_b`, from a presentation
`L_b = 𝒪(div ξ − div eₙ)` (moving lemma). -/
theorem degL_mul (a b : C.A01ˣ) : C.degL (a * b) = C.degL a + C.degL b := by
  obtain ⟨⟨n, W, hW, ξ⟩⟩ := C.exists_pres b
  obtain rfl : W = b * C.xU ^ n := Units.ext (by rw [hW, Units.val_mul])
  have h1 := degL_mul_mov ξ a
  have h2 := degL_mul_mov (C.eSec n) (a * b)
  have h3 := degL_mul_mov (C.eSec n) b
  have h4 := degL_mov ξ
  rw [← mul_assoc] at h1
  linarith

theorem degL_inv (a : C.A01ˣ) : C.degL a⁻¹ = -C.degL a := by
  have h := degL_mul a a⁻¹
  rw [mul_inv_cancel, degL_one] at h
  linarith

theorem degL_zpow (a : C.A01ˣ) (k : ℤ) : C.degL (a ^ k) = k * C.degL a := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, degL_one, zero_mul]
  | succ k ih => rw [zpow_add_one, degL_mul, ih]; ring
  | pred k ih =>
    rw [zpow_sub_one, degL_mul, ih, degL_inv]; ring

variable (C) in
theorem eSec_one_d : (C.eSec 1).d = C.d :=
  HasRank.unique (C.eSec 1).hd (HasRank.of_equiv C.quotX.symm (hasRank_of_basis (Pi.basisFun R _)))

variable (C) in
/-- **`deg L_{xᵏ} = k·d`** (`L_{xⁿ} = 𝒪(nE)`, `E = π^*∞`, D4d-1's twist convention). -/
theorem degL_xU_zpow (k : ℤ) : C.degL (C.xU ^ k) = k * C.d := by
  rw [degL_zpow, ← pow_one C.xU, degL_mov (C.eSec 1), eSec_one_d]

/-- **Regression on `ℙ¹_R`** (`P1Cover.self`, `d = 1`): `deg 𝒪(k) = deg L_{xᵏ} = k`. -/
theorem degL_self (k : ℤ) : (P1Cover.self (R := R)).degL ((P1Cover.self (R := R)).xU ^ k) = k := by
  rw [degL_xU_zpow]; show k * ((1 : ℕ) : ℤ) = k; rw [Nat.cast_one, mul_one]

end ArithCoh.Deligne.P1Cover
