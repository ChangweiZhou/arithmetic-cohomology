import RequestProject.Deligne.FieldChart
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Two-chart covers over a field from finite torsion-free chart algebras

The overlap coordinate maps are constructed from chart bases and localization.
The transition matrix is the actual change of those coordinates; neither a
matrix nor equality of chart ranks is supplied as geometric input.
-/

noncomputable section
open Polynomial LaurentPolynomial Module Matrix
universe u
namespace ArithCoh.Deligne
namespace FieldChart
variable {k : Type u} [Field k]
  {A01 : Type u} [CommRing A01] [Algebra k A01] (u0 : A01ˣ)
  {A : Type u} [CommRing A] [Algebra k[X] A]
  (σ : A →+* A01) {n : ℕ} (b : Basis (Fin n) k[X] A)
  (θ : k[X] →+* k[T;T⁻¹])
  (hθ : ∀ p, σ (algebraMap k[X] A p) = ψ u0 (θ p))

/-- The genuine overlap coordinates, with inverse obtained from bijectivity. -/
def chartEquiv (hσ : Function.Injective σ) (hu : IsUnit (θ X))
    (hfill : ∀ v : Lam k n, ∃ (N : ℕ) (w : Fin n → k[X]), θ X ^ N • v = fun i => θ (w i))
    (hloc : ∀ z : A01, ∃ (N : ℕ) (a : A), ψ u0 (θ X) ^ N * z = σ a) :
    Lam k n ≃ₗ[k] A01 :=
  LinearEquiv.ofBijective (chartMap u0 σ b)
    ⟨chartMap_injective u0 σ b θ hθ hσ hu hfill,
      chartMap_surjective u0 σ b θ hθ hu hloc⟩

/-- Any two actual overlap coordinate systems have a Laurent-linear change
of coordinates, even before the two chart ranks have been identified. -/
def change {m n : ℕ} (e : Lam k m ≃ₗ[k] A01) (f : Lam k n ≃ₗ[k] A01)
    (he : ∀ (p : k[T;T⁻¹]) (v : Lam k m), e (p • v) = ψ u0 p * e v)
    (hf : ∀ (p : k[T;T⁻¹]) (v : Lam k n), f (p • v) = ψ u0 p * f v) : Lam k m ≃ₗ[k[T;T⁻¹]] Lam k n where
  toFun v := f.symm (e v)
  invFun v := e.symm (f v)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by simp
  map_smul' p v := by
    apply f.injective
    simp only [LinearEquiv.apply_symm_apply, RingHom.id_apply]
    rw [hf, LinearEquiv.apply_symm_apply, he]

/-- Localization forces the chart ranks to agree. -/
theorem ranks_eq {m n : ℕ} (e : Lam k m ≃ₗ[k] A01) (f : Lam k n ≃ₗ[k] A01)
    (he : ∀ (p : k[T;T⁻¹]) (v : Lam k m), e (p • v) = ψ u0 p * e v)
    (hf : ∀ (p : k[T;T⁻¹]) (v : Lam k n), f (p • v) = ψ u0 p * f v) : m = n := by
  have h := (change u0 e f he hf).finrank_eq
  simpa only [Module.finrank_fin_fun] using h

end FieldChart

namespace P1Cover
variable {k : Type u} [Field k]
  {A0 A1 A01 : Type u} [CommRing A0] [CommRing A1] [CommRing A01]
  [Algebra k A0] [Algebra k A1] [Algebra k A01]
  [Algebra k[X] A0] [Algebra k[X] A1]
  [IsScalarTower k k[X] A0] [IsScalarTower k k[X] A1]
  (ρ0 : A0 →ₐ[k] A01) (ρ1 : A1 →ₐ[k] A01)

private def overlapUnit
    (hxy : ρ0 (algebraMap k[X] A0 X) * ρ1 (algebraMap k[X] A1 X) = 1) : A01ˣ :=
  ⟨ρ0 (algebraMap k[X] A0 X), ρ1 (algebraMap k[X] A1 X), hxy, by rwa [mul_comm]⟩

private lemma polynomial_compat (ρ : A0 →ₐ[k] A01) (p : k[X]) :
    ρ (algebraMap k[X] A0 p) =
      Polynomial.eval₂ (algebraMap k A01) (ρ (algebraMap k[X] A0 X)) p := by
  let f : k[X] →ₐ[k] A01 := ρ.comp (IsScalarTower.toAlgHom k k[X] A0)
  exact Polynomial.eval_unique f p

private lemma coord0
    (hxy : ρ0 (algebraMap k[X] A0 X) * ρ1 (algebraMap k[X] A1 X) = 1) (p : k[X]) :
    ρ0 (algebraMap k[X] A0 p) =
      FieldChart.ψ (overlapUnit ρ0 ρ1 hxy) (toLaurent p) := by
  rw [FieldChart.ψ, LaurentPolynomial.eval₂_toLaurent]
  exact polynomial_compat ρ0 p

private lemma coord1
    (hxy : ρ0 (algebraMap k[X] A0 X) * ρ1 (algebraMap k[X] A1 X) = 1) (p : k[X]) :
    ρ1 (algebraMap k[X] A1 p) =
      FieldChart.ψ (overlapUnit ρ0 ρ1 hxy) (invert (toLaurent p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [show monomial n c = Polynomial.C c * X ^ n from Polynomial.C_mul_X_pow_eq_monomial.symm]
    simp only [map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      invert_C, invert_T, FieldChart.ψ, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T]
    rw [show (overlapUnit ρ0 ρ1 hxy ^ (-1 : ℤ) : A01ˣ).val =
      ρ1 (algebraMap k[X] A1 X) by simp [overlapUnit]]
    rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply k k[X] A1 c,
      AlgHom.commutes]

variable
  (hxy : ρ0 (algebraMap k[X] A0 X) * ρ1 (algebraMap k[X] A1 X) = 1)
  (hρ0 : Function.Injective ρ0) (hρ1 : Function.Injective ρ1)
  (hloc0 : ∀ z : A01, ∃ (N : ℕ) (a : A0),
    ρ0 (algebraMap k[X] A0 X) ^ N * z = ρ0 a)
  (hloc1 : ∀ z : A01, ∃ (N : ℕ) (a : A1),
    ρ1 (algebraMap k[X] A1 X) ^ N * z = ρ1 a)

private def phi0 {n : ℕ} (b : Basis (Fin n) k[X] A0) : Lam k n ≃ₗ[k] A01 :=
  FieldChart.chartEquiv (overlapUnit ρ0 ρ1 hxy) ρ0.toRingHom b
    Polynomial.toLaurent (coord0 ρ0 ρ1 hxy) hρ0
    (by simpa using isUnit_T (R := k) 1)
    (by simpa using (FieldChart.fill_toLaurent (k := k)))
    (by simpa [FieldChart.ψ, overlapUnit] using hloc0)

private def phi1 {n : ℕ} (b : Basis (Fin n) k[X] A1) : Lam k n ≃ₗ[k] A01 :=
  FieldChart.chartEquiv (overlapUnit ρ0 ρ1 hxy) ρ1.toRingHom b
    (invert.toRingHom.comp Polynomial.toLaurent) (coord1 ρ0 ρ1 hxy) hρ1
    (by simpa using isUnit_T (R := k) (-1))
    (by simpa using (FieldChart.fill_invert (k := k)))
    (by simpa [FieldChart.ψ, overlapUnit] using hloc1)

/-- A cover with specified chart bases. Its transition matrices are constructed
from localization coordinates, rather than supplied as hypotheses. -/
def ofFieldWithBases {n : ℕ} (b0 : Basis (Fin n) k[X] A0)
    (b1 : Basis (Fin n) k[X] A1) : P1Cover k := by
  let e := phi0 ρ0 ρ1 hxy hρ0 hloc0 b0
  let f := phi1 ρ0 ρ1 hxy hρ1 hloc1 b1
  have he : ∀ p v, e (p • v) = FieldChart.ψ (overlapUnit ρ0 ρ1 hxy) p * e v :=
    FieldChart.chartMap_smul _ _ _
  have hf : ∀ p v, f (p • v) = FieldChart.ψ (overlapUnit ρ0 ρ1 hxy) p * f v :=
    FieldChart.chartMap_smul _ _ _
  let F := FieldChart.change (overlapUnit ρ0 ρ1 hxy) f e hf he
  let G := F.restrictScalars k
  let H := F.symm.restrictScalars k
  have hG : ∀ v, G ((T 1 : k[T;T⁻¹]) • v) = (T 1 : k[T;T⁻¹]) • G v := F.map_smul _
  have hH : ∀ v, H ((T 1 : k[T;T⁻¹]) • v) = (T 1 : k[T;T⁻¹]) • H v := F.symm.map_smul _
  refine {
    A0 := A0, A1 := A1, A01 := A01
    ρ0 := ρ0, ρ1 := ρ1
    x0 := algebraMap k[X] A0 X, y1 := algebraMap k[X] A1 X, hxy := hxy
    d := n
    e0 := b0.equivFun.restrictScalars k
    e1 := b1.equivFun.restrictScalars k
    e01 := e.symm
    he0 := ?_, he1 := ?_, he01 := ?_
    g := lamMat G.toLinearMap, g' := lamMat H.toLinearMap
    hgg := ?_, hg'g := ?_, hr0 := ?_, hr1 := ?_ }
  · intro a
    change b0.equivFun ((algebraMap k[X] A0 X) * a) = X • b0.equivFun a
    rw [← Algebra.smul_def, map_smul]
  · intro a
    change b1.equivFun ((algebraMap k[X] A1 X) * a) = X • b1.equivFun a
    rw [← Algebra.smul_def, map_smul]
  · intro c
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
    simp [FieldChart.ψ, overlapUnit]
  · apply mulVec_injective
    intro v
    rw [← mulVec_mulVec, lamMat_mulVec _ hH, lamMat_mulVec _ hG, one_mulVec]
    exact F.apply_symm_apply v
  · apply mulVec_injective
    intro v
    rw [← mulVec_mulVec, lamMat_mulVec _ hG, lamMat_mulVec _ hH, one_mulVec]
    exact F.symm_apply_apply v
  · intro a
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (FieldChart.chartMap_coords _ _ b0 Polynomial.toLaurent (coord0 ρ0 ρ1 hxy) a).symm
  · intro a
    rw [rB_apply, lamMat_mulVec _ hG]
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    change ρ1 a = e (e.symm (f (iI k n (b1.equivFun a))))
    rw [LinearEquiv.apply_symm_apply]
    exact (FieldChart.chartMap_coords _ _ b1 (invert.toRingHom.comp Polynomial.toLaurent)
      (coord1 ρ0 ρ1 hxy) a).symm

/-- Finite torsion-free chart algebras over `k[X]` give a genuine `P1Cover`.
The PID theorem supplies the chart bases, and localization proves their ranks
agree. No equality of ranks, overlap matrix, or perfect model is assumed. -/
def ofField [Module.Finite k[X] A0] [Module.IsTorsionFree k[X] A0]
    [Module.Finite k[X] A1] [Module.IsTorsionFree k[X] A1] : P1Cover k := by
  let b0 := Module.finBasis k[X] A0
  let b1 := Module.finBasis k[X] A1
  let e := phi0 ρ0 ρ1 hxy hρ0 hloc0 b0
  let f := phi1 ρ0 ρ1 hxy hρ1 hloc1 b1
  have h : Module.finrank k[X] A0 = Module.finrank k[X] A1 :=
    FieldChart.ranks_eq (overlapUnit ρ0 ρ1 hxy) e f
      (FieldChart.chartMap_smul _ _ _) (FieldChart.chartMap_smul _ _ _)
  exact ofFieldWithBases ρ0 ρ1 hxy hρ0 hρ1 hloc0 hloc1 b0
    (b1.reindex (finCongr h.symm))

end P1Cover
end ArithCoh.Deligne
