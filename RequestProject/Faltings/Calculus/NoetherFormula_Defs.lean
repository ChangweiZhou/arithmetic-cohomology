module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import RequestProject.Faltings.Calculus.SurfaceData
public import RequestProject.Faltings.Calculus.ArakelovSetup
public import RequestProject.Archimedean.WentworthConstants

/-!
# §6 Noether's formula: definitions (Theorem 6 data)

For a semi-stable regular `p : X → B = Spec(R)`: `δ = Σ_v δ_v` with
`δ_v = log(q_v)·(# singular points of F_v)` for `v ∈ Sf` and
`δ_v = ε_v·δ(X_v)`, `ε_v ∈ {1,2}`, for `v ∈ S∞` (`δ(X_v)` = §3 δ-function).
Volumes on `RF(X, ·)` are normalized to the canonical hermitian metric
volume, putting canonical metrics on `λ(Rp_* ω_X)`, `λ(Rp_* ω_X^{⊗2})`.
Hermitian degrees are abstract (`HermPic`/`HermDeg`): tensor = addition,
degree additive. The archimedean defect differs from `δ(X_v)` only by a
*fixed* constant (§6 final paragraph). The bridge to the repo's
`faltingsDelta` is a NAMED hypothesis.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

open ArithCoh.Archimedean.Wentworth

/-- Place data for the discriminant term `δ` (Theorem 6): finite places
    carry `log(q_v)` and the singular-point count; infinite places carry
    `ε_v ∈ {1,2}` and the §3 δ-function value. -/
public structure NoetherPlaces where
  nFin : ℕ
  nInf : ℕ
  singCount : Fin nFin → ℕ
  logQ : Fin nFin → ℝ
  epsInf : Fin nInf → ℝ
  epsInf_mem : ∀ v, epsInf v = 1 ∨ epsInf v = 2
  deltaInf : Fin nInf → ℝ

/-- The discriminant term `δ = Σ_v δ_v` of Theorem 6. -/
@[expose] public def noetherDelta (P : NoetherPlaces) : ℝ :=
  ∑ v : Fin P.nFin, P.logQ v * (P.singCount v : ℝ)
    + ∑ v : Fin P.nInf, P.epsInf v * P.deltaInf v

/-- Abstract hermitian Picard group: tensor product is the group operation. -/
public structure HermPic where
  L : Type

/-- Hermitian degree map: additive under tensor product. -/
public structure HermDeg (HP : HermPic) [AddCommGroup HP.L] where
  hdeg : HP.L → ℝ
  hdeg_add : ∀ a b, hdeg (a + b) = hdeg a + hdeg b

variable {HP : HermPic} [AddCommGroup HP.L]

/-- Degree of the trivial bundle. -/
public theorem HermDeg.hdeg_zero (hd : HermDeg HP) : hd.hdeg 0 = 0 := by
  have h := hd.hdeg_add (0 : HP.L) 0
  simp at h; linarith

/-- Degree of a tensor power, by additivity. -/
public theorem HermDeg.hdeg_nsmul (hd : HermDeg HP) (l : HP.L) (n : ℕ) :
    hd.hdeg (n • l) = n * hd.hdeg l := by
  induction n with
  | zero => rw [zero_nsmul, hd.hdeg_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [succ_nsmul, hd.hdeg_add, ih]
    push_cast; ring

/-- The Noether data: determinant lines `λ(Rp_* ω_X)`, `λ(Rp_* O_X)` with
    normalized metrics, and boundary bundles `O(A_j)` with rational
    coefficients ("for some rational numbers `c_0, …, c_r`"). -/
public structure NoetherData (X : ArithmeticSurface) (Div : Type)
    [AddCommGroup Div] [Module ℝ Div] (S : ArakelovSetup X Div)
    (HP : HermPic) where
  places : NoetherPlaces
  lambdaOmega : HP.L
  lambdaO : HP.L
  nBdry : ℕ
  bdryLine : Fin nBdry → HP.L
  bdryCoeff : Fin nBdry → ℚ

/-- The archimedean defect: at each infinite place the invariant differs
    from the §3 δ-function value only by a *fixed* constant
    (final paragraph of §6). -/
public structure ArchimedeanDefect (P : NoetherPlaces) where
  c : ℝ
  defectInf : Fin P.nInf → ℝ
  defect_eq : ∀ v, defectInf v = P.epsInf v * (P.deltaInf v + c)

/-- NAMED ANALYTIC HYPOTHESIS: the paper's §3 δ-function value `δ(X_v)`
    equals the repo's Faltings delta invariant. -/
@[expose] public def deltaFnBridge (B : BosonizationData) (δv : ℝ) : Prop :=
  δv = B.faltingsDelta
end ArithCoh.Faltings.Calculus.Formal
