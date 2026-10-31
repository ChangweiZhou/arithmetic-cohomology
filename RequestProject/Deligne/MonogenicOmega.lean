import RequestProject.Deligne.MonogenicCover
import RequestProject.Deligne.RROmega

/-!
# `OmegaData` for monogenic covers: `Θ = Tr(·/∂F₀)` (worker D, MG1)

For `D : MonoData R` (any commutative ring `R`) and `w = x^{mn−2}` (`hw`):
* `theta`: `Θ(z) = x^{-mn} ℓ(z)`, `ℓ` Euler's functional on `A₀₁ = R[y^±][r₁]/(F₁)`. By Euler,
  `ℓ = Tr(·/∂F₁)`, and `∂F₁ = x^{-mn} ∂F₀` (differentiate `F₁(x⁻¹, x^{-m} r₀) = x^{-m(n+1)} F₀`),
  so `Θ = Tr(·/∂F₀)`.
* `theta_frame`: the dual coordinates of `Θ` are `tw(mn − mi) ∘ δ`, so perfectness is
  Euler's `delta_bijective` (MonogenicAlg).
* `theta_chart0`: `Θ(ρ₀(a) bᵢ) = δ₀(a)ᵢ`, the chart-0 lattice `ω|_{U₀} = A₀ η` with
  `c₀ = δ₀⁻¹` (Euler's dual basis of `A₀`).
* `theta_chart1`: `Θ(w ρ₁(c) bᵢ) = (rB (dualM g′) δ₁(c))ᵢ`, the chart-1 lattice in D4d-1's
  convention `dualM g′ = x^{-2} g′ᵀ`. **Degree bookkeeping**: `g′ = diag(x^{mi})`; the left
  side is `x^{-mn} · x^{mn−2+mi} δ₁(c)ᵢ(x⁻¹)` and the right side is `x^{-2} x^{mi} δ₁(c)ᵢ(x⁻¹)`.
  This forces **`w = x^{mn−2}`**, i.e. `ω_X ≅ L_{x^{mn−2}}` is chart-trivial. Checks: `ℙ¹` (`n = 0`): `w = x^{-2}`, as in
  `selfOmega`; Weierstrass (`n = 2, m = 1`): `w = 1`.
* **`omega`**: `RR.P1C.OmegaData D.cover`. `rr12Mono`, `thetaMono`: Theorem 9.9(iii) and the
  theta form on monogenic covers; Mumford is the only remaining input.

**General** (every monogenic cover over every commutative ring; connected base for `rr12Mono`).
-/

noncomputable section
open Polynomial LaurentPolynomial Matrix
universe u

namespace ArithCoh.Deligne.Mgc.MonoData

variable {R : Type u} [CommRing R] (D : MonoData R)

theorem root_frame (i : Fin (D.n + 1)) :
    D.e01.symm (Pi.single i 1) =
      AdjoinRoot.of (ovP D.F1) (T (-((D.m : ℤ) * (i : ℕ)))) * AdjoinRoot.root (ovP D.F1) ^ (i : ℕ) := by
  apply D.e01.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  rw [e01_apply, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, ← pb_apply D.hF01 D.hd01,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, smul_eq_mul, mul_one]
    rw [← T_add, add_neg_cancel, T_zero, map_one]
  · rw [if_neg h, if_neg (Ne.symm h), smul_zero, mul_zero, map_zero]

theorem frame_eq_rho0 (i : Fin (D.n + 1)) :
    D.e01.symm (Pi.single i 1) = D.rho0 (AdjoinRoot.root D.F0 ^ (i : ℕ)) := by
  rw [root_frame, map_pow, rho0_root, mul_pow, ← map_pow, T_pow, mul_comm]
  congr 3; ring

theorem frame_eq_rho1 (i : Fin (D.n + 1)) :
    D.e01.symm (Pi.single i 1) = AdjoinRoot.of (ovP D.F1) (T (-((D.m : ℤ) * (i : ℕ)))) *
      D.rho1 (AdjoinRoot.root D.F1 ^ (i : ℕ)) := by
  rw [root_frame, map_pow, rho1_root]


theorem ell_of_mul {B : Type u} [CommRing B] {f : B[X]} (hf : f.Monic) {n : ℕ}
    (hd : f.natDegree = n + 1) (c : B) (z : AdjoinRoot f) :
    ell hf hd (AdjoinRoot.of f c * z) = c * ell hf hd z := by
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- **`Θ = Tr(·/∂F₀)` on the overlap**, `z ↦ x^{-mn} ℓ(z)`: `ℓ` is Euler's functional
(coefficient of `r₁ⁿ`, `= Tr(·/∂F₁)`), and `∂F₁ = x^{-mn} ∂F₀` under `r₁ = x^{-m} r₀`. -/
def theta : D.A01 →ₗ[R] R[T;T⁻¹] :=
  LinearMap.mulLeft R (T (-((D.m : ℤ) * D.n))) ∘ₗ
    (invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toLinearMap ∘ₗ (ell D.hF01 D.hd01).restrictScalars R

theorem theta_apply (z : D.A01) :
    D.theta z = T (-((D.m : ℤ) * D.n)) * invert (ell D.hF01 D.hd01 z) := rfl

theorem theta_rho0 (a : AdjoinRoot D.F0) :
    D.theta (D.rho0 a) = toLaurent (ell D.hF0 D.hd0 a) := by
  rw [theta_apply, ell, Module.Basis.coord_apply, repr_rho0, Fin.val_last, T_pow, map_mul,
    involutive_invert, invert_T, ← mul_assoc, ← T_add,
    show -((D.m : ℤ) * D.n) + -((D.n : ℤ) * -(D.m : ℤ)) = 0 by ring, T_zero, one_mul]
  rfl

theorem theta_rho1 (k : ℤ) (c : AdjoinRoot D.F1) :
    D.theta (AdjoinRoot.of (ovP D.F1) (T k) * D.rho1 c) =
      T (-((D.m : ℤ) * D.n) - k) * invert (toLaurent (ell D.hF1 D.hd1 c)) := by
  rw [theta_apply, ell_of_mul, ell, Module.Basis.coord_apply, repr_rho1, map_mul, invert_T,
    ← mul_assoc, ← T_add, sub_eq_add_neg]
  rfl


/-- The dual coordinates of `Θ` are `tw(mn − mi)` of Euler's dual coordinates `δ`. -/
theorem theta_frame (z : D.A01) (i : Fin (D.n + 1)) :
    D.theta (z * D.e01.symm (Pi.single i 1)) =
      tw ((D.m : ℤ) * D.n + -((D.m : ℤ) * (i : ℕ))) (delta D.hF01 D.hd01 z i) := by
  rw [root_frame, mul_left_comm, theta_apply, ell_of_mul, delta_apply, tw_apply]
  simp only [map_mul, invert_T]
  rw [← mul_assoc, ← T_add]
  congr 2; ring

theorem theta_x_mul (a : D.A01) :
    D.theta (D.rho0 (AdjoinRoot.of _ X) * a) = T 1 * D.theta a := by
  rw [rho0_of, base0_eq, toLaurent_X, invert_T, theta_apply, theta_apply, ell_of_mul, map_mul,
    invert_T, neg_neg]
  ring

theorem theta_chart0 (a : AdjoinRoot D.F0) (i : Fin (D.n + 1)) :
    D.theta (D.rho0 a * D.e01.symm (Pi.single i 1)) = toLaurent (delta D.hF0 D.hd0 a i) := by
  rw [frame_eq_rho0, ← map_mul, theta_rho0, ← delta_apply]

theorem theta_chart1 (c : AdjoinRoot D.F1) (i : Fin (D.n + 1)) :
    D.theta (AdjoinRoot.of (ovP D.F1) (T (2 - (D.m : ℤ) * D.n)) * D.rho1 c *
      D.e01.symm (Pi.single i 1)) = rB (dualM D.gM') (delta D.hF1 D.hd1 c) i := by
  rw [frame_eq_rho1, show AdjoinRoot.of (ovP D.F1) (T (2 - (D.m : ℤ) * D.n)) * D.rho1 c *
      (AdjoinRoot.of (ovP D.F1) (T (-((D.m : ℤ) * (i : ℕ)))) *
        D.rho1 (AdjoinRoot.root D.F1 ^ (i : ℕ))) =
      AdjoinRoot.of (ovP D.F1) (T (2 - (D.m : ℤ) * D.n + -((D.m : ℤ) * (i : ℕ)))) *
        D.rho1 (c * AdjoinRoot.root D.F1 ^ (i : ℕ)) by
    rw [T_add, map_mul, map_mul]; ring,
    theta_rho1, ← delta_apply, rB_apply, dualM, smul_mulVec, gM', diagonal_transpose,
    Pi.smul_apply, mulVec_diagonal, iI_apply, smul_eq_mul, ← mul_assoc, ← T_add]
  congr 2; ring

/-- **`OmegaData` for a monogenic cover**: `Θ = Tr(·/∂F₀)` (`theta`), `ω = L_w` with
`w = x^{mn−2}` (`hw`, in the overlap variable `y = x⁻¹`). The chart lattices are Euler's dual
bases: `c₀ = δ₀⁻¹`, `c₁ = δ₁⁻¹`. -/
def omega (w : D.A01ˣ)
    (hw : (w : D.A01) = AdjoinRoot.of (ovP D.F1) (T (2 - (D.m : ℤ) * D.n))) :
    RR.P1C.OmegaData D.cover where
  w := w
  Θ := D.theta
  hΘ a := D.theta_x_mul a
  bij := by
    have h : ⇑(LinearMap.pi fun i : Fin D.cover.d =>
        D.theta ∘ₗ LinearMap.mulRight R (D.cover.e01.symm (Pi.single i 1))) =
        ⇑(((deltaE D.hF01 D.hd01).restrictScalars R).trans
          (LinearEquiv.piCongrRight fun i : Fin (D.n + 1) =>
            tw ((D.m : ℤ) * D.n + -((D.m : ℤ) * (i : ℕ))))) := by
      funext z i
      exact D.theta_frame z i
    exact (congrArg Function.Bijective h).mpr (LinearEquiv.bijective _)
  c0 := ((deltaE D.hF0 D.hd0).restrictScalars R).symm
  h0 n0 := funext fun i => by
    change D.theta (D.rho0 _ * D.e01.symm (Pi.single i 1)) = _
    rw [theta_chart0, iA_apply]
    exact congrArg (fun v => toLaurent (v i)) ((deltaE D.hF0 D.hd0).apply_symm_apply n0)
  c1 := ((deltaE D.hF1 D.hd1).restrictScalars R).symm
  h1 n1 := funext fun i => by
    change D.theta (↑w * D.rho1 _ * D.e01.symm (Pi.single i 1)) = _
    rw [hw]
    exact (D.theta_chart1 _ i).trans
      (congrArg (fun v => rB (dualM D.gM') v i) ((deltaE D.hF1 D.hd1).apply_symm_apply n1))

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] (w : D.A01ˣ)
  (hw : (w : D.A01) = AdjoinRoot.of (ovP D.F1) (T (2 - (D.m : ℤ) * D.n)))

open TensorProduct in
/-- **Theorem 9.9(iii) on a monogenic cover**, `ω` the trace dual (`omega`): only Mumford
remains. `det E = L_t`, `λ(E) = LE`, rank `r`. -/
def rr12Mono (t : D.cover.A01ˣ) {LE : Type u} [AddCommGroup LE] [Module R LE]
    [Module.Invertible R LE] (r : ℕ)
    (μ : RR.MumfordIso R (D.cover.L 1).lam (D.cover.pr (D.omega w hw).w (D.omega w hw).w)) :
    ⨂[R]^12 LE ⊗[R] ⨂[R]^12 (RR.ic2 R LE (D.cover.L 1).lam (D.cover.L t).lam r) ≃ₗ[R]
      ⨂[R]^r (D.cover.pr (D.omega w hw).w (D.omega w hw).w) ⊗[R]
        ⨂[R]^6 (D.cover.pr t (t * (D.omega w hw).w⁻¹)) :=
  RR.P1C.rr12Omega (D.omega w hw) t r μ

open TensorProduct in
/-- **The theta form on a monogenic cover** (`S = L_s`, `s² = w`): only Mumford remains. -/
def thetaMono {s : D.cover.A01ˣ} (hs : s * s = (D.omega w hw).w)
    (μ : RR.MumfordIso R (D.cover.L 1).lam (D.cover.pr (D.omega w hw).w (D.omega w hw).w)) :
    ⨂[R]^4 (((D.cover.L s).lam ⊗[R] (D.cover.L s).lam) ⊗[R] (D.cover.L 1).lam) ≃ₗ[R] R :=
  RR.P1C.thetaOmega (D.omega w hw) hs μ

end ArithCoh.Deligne.Mgc.MonoData
