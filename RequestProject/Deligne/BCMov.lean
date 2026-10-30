import RequestProject.Deligne.CanonicalPairing
import RequestProject.Deligne.LamBaseChange

/-!
# Principal quotients and moving sections under base change (worker E, MT7b)

* `qBC S s : S ⊗ A/s ≃ₐ[S] (S ⊗ A)/(1 ⊗ s)`, `qBC_tmul`: right exactness for a principal
  quotient of an `R`-algebra `A`. **General.**
* `P1CoverBC.inc0/inc1/inc01`, `hs_bc`: `a ↦ 1 ⊗ a` into the charts of `C_S`; the moving-section
  equation is preserved.
* **`P1CoverBC.movBC`**: a moving section `σ` of `L_w` on `C` gives the moving section
  `(1 ⊗ s₀, 1 ⊗ c)` of `L_{1⊗w}` on `C_S`, with the same rank `d` (`HasRank.baseChange`
  through `qBC`). **General** (connected nontrivial `R`, `S`).
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC

section QBC
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S] {A : Type u} [CommRing A]
  [Algebra R A] (s : A)

/-- `(S ⊗ A)/(1 ⊗ s) → S ⊗ A/s`. -/
def qBCinv : ((S ⊗[R] A) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] s}) →ₐ[S] S ⊗[R] (A ⧸ Ideal.span {s}) :=
  Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.map (AlgHom.id S S) (Ideal.Quotient.mkₐ R _))
    (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self s), tmul_zero, mul_zero])

/-- `A/s → (S ⊗ A)/(1 ⊗ s)`. -/
def qBCaux : (A ⧸ Ideal.span {s}) →ₐ[R] (S ⊗[R] A) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] s} :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp Algebra.TensorProduct.includeRight)
    (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      show _ * Ideal.Quotient.mk (Ideal.span {(1 : S) ⊗ₜ[R] s}) ((1 : S) ⊗ₜ[R] s) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact mul_zero (M₀ := (S ⊗[R] A) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] s}) _)

/-- `S ⊗ A/s → (S ⊗ A)/(1 ⊗ s)`. -/
def qBCfwd : S ⊗[R] (A ⧸ Ideal.span {s}) →ₐ[S] (S ⊗[R] A) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] s} :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (qBCaux S s) (fun x y => mul_comm (Algebra.ofId S _ x) (qBCaux S s y))

lemma qBCfwd_tmul (x : S) (a : A) :
    qBCfwd S s (x ⊗ₜ Ideal.Quotient.mk _ a) = x • Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) := by
  rw [qBCfwd, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
  exact (Algebra.smul_def _ _).symm

lemma qBCinv_mk (x : S) (a : A) :
    qBCinv S s (Ideal.Quotient.mk _ (x ⊗ₜ[R] a)) = x ⊗ₜ[R] Ideal.Quotient.mk _ a := rfl

/-- **Right exactness for a principal quotient**: `S ⊗ A/s ≃ (S ⊗ A)/(1 ⊗ s)`. -/
def qBC : S ⊗[R] (A ⧸ Ideal.span {s}) ≃ₐ[S] (S ⊗[R] A) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] s} :=
  AlgEquiv.ofAlgHom (qBCfwd S s) (qBCinv S s)
    (AlgHom.ext fun z => by
      show qBCfwd S s (qBCinv S s z) = z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective S (Ideal.span {(1 : S) ⊗ₜ[R] s}) z
      induction z using TensorProduct.induction_on with
      | zero => rw [_root_.map_zero, _root_.map_zero, _root_.map_zero]
      | add a b ha hb => rw [_root_.map_add, _root_.map_add, _root_.map_add, ha, hb]
      | tmul x a =>
        rw [Ideal.Quotient.mkₐ_eq_mk, qBCinv_mk, qBCfwd_tmul,
          show x ⊗ₜ[R] a = x • ((1 : S) ⊗ₜ[R] a) by rw [smul_tmul', smul_eq_mul, mul_one],
          ← Ideal.Quotient.mkₐ_eq_mk S, AlgHom.map_smul_of_tower])
    (AlgHom.ext fun z => by
      show qBCinv S s (qBCfwd S s z) = z
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul x q =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [qBCfwd_tmul, map_smul, qBCinv_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one])

lemma qBC_tmul (x : S) (a : A) :
    qBC S s (x ⊗ₜ Ideal.Quotient.mk _ a) = x • Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) :=
  qBCfwd_tmul S s x a

end QBC

namespace P1CoverBC
open ArithCoh.Deligne.P1Cover
variable {R : Type u} [CommRing R] (C : P1Cover R) (S : Type u) [CommRing S] [Algebra R S]

/-- `a ↦ 1 ⊗ a` into the base-changed chart rings. -/
def inc0 (a : C.A0) : (C.baseChange S).A0 := (1 : S) ⊗ₜ[R] a
def inc1 (c : C.A1) : (C.baseChange S).A1 := (1 : S) ⊗ₜ[R] c
def inc01 (z : C.A01) : (C.baseChange S).A01 := (1 : S) ⊗ₜ[R] z

lemma ρ0_inc0 (a : C.A0) : (C.baseChange S).ρ0 (inc0 C S a) = inc01 C S (C.ρ0 a) := rfl
lemma ρ1_inc1 (c : C.A1) : (C.baseChange S).ρ1 (inc1 C S c) = inc01 C S (C.ρ1 c) := rfl
lemma inc1_add_mul (c : C.A1) :
    (1 : (C.baseChange S).A1) + (C.baseChange S).y1 * inc1 C S c = inc1 C S (1 + C.y1 * c) := by
  show (1 : S ⊗[R] C.A1) + (1 : S) ⊗ₜ[R] C.y1 * (1 : S) ⊗ₜ[R] c = (1 : S) ⊗ₜ[R] (1 + C.y1 * c)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, tmul_add, Algebra.TensorProduct.one_def]
lemma inc01_mul (z z' : C.A01) : inc01 C S (z * z') = inc01 C S z * inc01 C S z' := by
  show (1 : S) ⊗ₜ[R] (z * z') = (1 : S) ⊗ₜ[R] z * (1 : S) ⊗ₜ[R] z'
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
lemma unitBC_val' (w : C.A01ˣ) : ((C.unitBC S w : (C.baseChange S).A01ˣ) : (C.baseChange S).A01) =
    inc01 C S w := rfl

/-- The moving-section equation after base change. -/
lemma hs_bc {w : C.A01ˣ} {s0 : C.A0} {c : C.A1} (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) :
    (C.baseChange S).ρ0 (inc0 C S s0) = ↑(C.unitBC S w) *
      (C.baseChange S).ρ1 (1 + (C.baseChange S).y1 * inc1 C S c) := by
  rw [inc1_add_mul, ρ0_inc0, ρ1_inc1, hs, unitBC_val', inc01_mul]

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] [Nontrivial S]
  [PreconnectedSpace (PrimeSpectrum S)]

/-- **A moving section, base changed**: `s₀ ↦ 1 ⊗ s₀`, `c ↦ 1 ⊗ c`, same rank (`qBC`). -/
def movBC {w : C.A01ˣ} (σ : C.MovSec w) : (C.baseChange S).MovSec (C.unitBC S w) where
  s0 := inc0 C S σ.s0
  c := inc1 C S σ.c
  hs := hs_bc C S σ.hs
  d := σ.d
  hd := HasRank.of_equiv (qBC S σ.s0).toLinearEquiv (σ.hd.baseChange S)

end P1CoverBC

end ArithCoh.Deligne.BC
