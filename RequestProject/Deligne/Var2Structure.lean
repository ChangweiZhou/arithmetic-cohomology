import RequestProject.Deligne.DetPairing

/-!
# The structures (7.6) on the two sides of (7.5.1) (D4f-1)

Over any nontrivial commutative ring, for line bundles on two-chart curves (D3b-1's `CBun`).

**Determinant side** `M(L) = (det Rf_*(L − 𝒪))^{⊗2}` (`mDet`):
* **(7.6.1)** `mDetMul`: `M(L ⊗ N) ≃ M(L) ⊗ M(N) ⊗ ⟨L, N⟩ ⊗ ⟨N, L⟩` for **arbitrary** `L`, `N`, with
  D3b-1's `⟨·,·⟩ = pairDet`. The underlying line identity is
  `Hom(O, LN) ≃ Hom(O, L) ⊗ Hom(O, N) ⊗ Hom(L ⊗ N, LN ⊗ O)` (`mulLine`).
* **(7.6.2)** `mDetDual`: `M(L^{-1} ⊗ ω) ≃ M(L)`, from Serre duality `λ(ω ⊗ L^{-1}) ≃ λ(L)`.

**Pairing side** for `L = 𝒪(D)` (`mPair = Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`, the target of D4e-1's
`var2OfSerreData`):
* **(7.6.1)** `mPairMul` for `L = 𝒪(D)`, `N = 𝒪(E)`, `L ⊗ N = 𝒪(D + E)`:
  `M(L ⊗ N) ≃ M(L) ⊗ M(N) ⊗ (⟨𝒪(D), N⟩ ⊗ ⟨𝒪(E), L⟩)`. The proof uses D3's additivity in the
  divisor (`pairingAdd`) and multiplicativity in the bundle (`pairingMul`).
* Under (7.2.1) (`pairDetDivisor`), `⟨𝒪(D), N⟩ ⊗ ⟨𝒪(E), L⟩` matches the determinant-side factor
  `⟨L, N⟩ ⊗ ⟨N, L⟩`.

**Not covered.**
* Commutativity of (7.5.1) with these structures (Deligne: "respects both structures"; up to
  sign suffices in 7.11).
* The pairing side of (7.6.2), which needs `ω ⊗ L^{-1}` in the form `𝒪(D')`.

`NP` is a type synonym (a plain `def`) for the norm line, so that tensor products of norm lines carry their
additive-group structure.
-/

noncomputable section

open TensorProduct Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

section Lines

variable {R : Type u} [CommRing R]

/-- `Hom(A, B) ⊗ Hom(B, C) ≃ Hom(A, C)` for lines. -/
def compLine (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module.Invertible R A] [Module.Invertible R B]
    [Module.Invertible R C] : (A →ₗ[R] B) ⊗[R] (B →ₗ[R] C) ≃ₗ[R] (A →ₗ[R] C) :=
  (homTensorInv A B B C).trans ((LinearEquiv.arrowCongr (TensorProduct.comm R A B)
    (LinearEquiv.refl R _)).trans (homCancel (Λ := B) A C).symm)

/-- **The line identity behind (7.6.1)**:
`Hom(O, LN) ≃ Hom(O, L) ⊗ Hom(O, N) ⊗ Hom(L ⊗ N, LN ⊗ O)`. -/
def mulLine (O L N LN : Type u) [AddCommGroup O] [Module R O] [AddCommGroup L] [Module R L]
    [AddCommGroup N] [Module R N] [AddCommGroup LN] [Module R LN] [Module.Invertible R O]
    [Module.Invertible R L] [Module.Invertible R N] [Module.Invertible R LN] :
    (O →ₗ[R] LN) ≃ₗ[R] ((O →ₗ[R] L) ⊗[R] (O →ₗ[R] N)) ⊗[R] (L ⊗[R] N →ₗ[R] LN ⊗[R] O) :=
  ((homCancel (Λ := O) O LN).trans (LinearEquiv.arrowCongr (LinearEquiv.refl R _)
      (TensorProduct.comm R O LN))).trans
    ((compLine (O ⊗[R] O) (L ⊗[R] N) (LN ⊗[R] O)).symm.trans
      (TensorProduct.congr (homTensorInv O O L N).symm (LinearEquiv.refl R _)))

end Lines

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

/-- **`M(L) = (det Rf_*(L − 𝒪))^{⊗2}`**, the left side of (7.5.1). -/
abbrev mDet (O L : CBun R A0 A1) : Type u := (O.lam →ₗ[R] L.lam) ⊗[R] (O.lam →ₗ[R] L.lam)

set_option maxHeartbeats 4000000 in
/-- **(7.6.1), determinant side**: `M(L ⊗ N) ≃ M(L) ⊗ M(N) ⊗ ⟨L, N⟩ ⊗ ⟨N, L⟩`. -/
def mDetMul (O L N LN NL : CBun R A0 A1) (e : LN.lam ≃ₗ[R] NL.lam) :
    mDet O LN ≃ₗ[R] (mDet O L ⊗[R] mDet O N) ⊗[R] (pairDet O L N LN ⊗[R] pairDet O N L NL) :=
  (TensorProduct.congr (mulLine O.lam L.lam N.lam LN.lam)
      (mulLine O.lam L.lam N.lam LN.lam)).trans
    ((TensorProduct.tensorTensorTensorComm R _ _ _ _).trans
      (TensorProduct.congr (TensorProduct.tensorTensorTensorComm R _ _ _ _)
        (TensorProduct.congr (LinearEquiv.refl R _) (pairDetComm O L N LN NL e))))

/-- **(7.6.2), determinant side**: `M(L^{-1} ⊗ ω) ≃ M(L)`, by Serre duality
`λ(ω ⊗ L^{-1}) ≃ λ(L)`. -/
def mDetDual (O L ωL : CBun R A0 A1) (s1 : ωL.lam ≃ₗ[R] L.lam) :
    mDet O ωL ≃ₗ[R] mDet O L :=
  TensorProduct.congr (LinearEquiv.arrowCongr (LinearEquiv.refl R _) s1)
    (LinearEquiv.arrowCongr (LinearEquiv.refl R _) s1)

/-- `Hom(A, P ⊗ Q) ≃ Hom(A, P) ⊗ Q` for a line `A`. -/
def homTensorRight {A P Q : Type u} [AddCommGroup A] [Module R A] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [Module.Invertible R A] :
    (A →ₗ[R] P ⊗[R] Q) ≃ₗ[R] (A →ₗ[R] P) ⊗[R] Q :=
  (homInvEquiv A (P ⊗[R] Q)).trans ((rearr P Q (Module.Dual R A)).trans
    (TensorProduct.congr (homInvEquiv A P).symm (LinearEquiv.refl R Q)))

/-- The norm line `⟨𝒪(D), M⟩`, as a type synonym (a plain `def`; its additive structure comes from
`AddCommGroup`, so tensor products of norm lines are additive groups). -/
def NP (D : EffDiv R A0) (B : CBun R A0 A1) : Type u := D.pairing B.M0

instance (D : EffDiv R A0) (B : CBun R A0 A1) : AddCommGroup (NP D B) :=
  inferInstanceAs (AddCommGroup (D.pairing B.M0))
instance (D : EffDiv R A0) (B : CBun R A0 A1) : Module R (NP D B) :=
  inferInstanceAs (Module R (D.pairing B.M0))

/-- `⟨𝒪(D), B⟩ ≃ NP D B`. -/
def npE (D : EffDiv R A0) (B : CBun R A0 A1) : D.pairing B.M0 ≃ₗ[R] NP D B := LinearEquiv.refl R _

instance (D : EffDiv R A0) (B : CBun R A0 A1) : Module.Invertible R (NP D B) :=
  .congr (npE D B)

/-- `⟨𝒪(D), LN⟩ ≃ ⟨𝒪(D), L⟩ ⊗ ⟨𝒪(D), N⟩` from `LN(U₀) ≅ L(U₀) ⊗ N(U₀)`. -/
def npMul (D : EffDiv R A0) (L N LN : CBun R A0 A1) (ι : LN.M0 ≃ₗ[A0] L.M0 ⊗[A0] N.M0) :
    NP D LN ≃ₗ[R] NP D L ⊗[R] NP D N :=
  (npE D LN).symm.trans ((pairingCongr D ι).trans ((pairingMul D L.fr0 N.fr0).symm.trans
    (TensorProduct.congr (npE D L) (npE D N))))

/-- `⟨𝒪(D + E), B⟩ ≃ ⟨𝒪(D), B⟩ ⊗ ⟨𝒪(E), B⟩` (D3's `pairingAdd`). -/
def npAdd (D E : EffDiv R A0) (B : CBun R A0 A1) : NP (D.add E) B ≃ₗ[R] NP D B ⊗[R] NP E B :=
  (npE (D.add E) B).symm.trans ((D.pairingAdd E B.fr0).symm.trans
    (TensorProduct.congr (npE D B) (npE E B)))

/-- **The right side of (7.5.1)** for `L = 𝒪(D)`: `M(L) = ⟨𝒪(D), L⟩ ⊗ ⟨𝒪(D), ω⟩^{-1}`. -/
abbrev mPair (D : EffDiv R A0) (L ω : CBun R A0 A1) : Type u := NP D ω →ₗ[R] NP D L

set_option maxHeartbeats 4000000 in
/-- **(7.6.1), pairing side** for `L = 𝒪(D)`, `N = 𝒪(E)`, `L ⊗ N = 𝒪(D + E)`:
`M(L ⊗ N) ≃ M(L) ⊗ M(N) ⊗ (⟨𝒪(D), N⟩ ⊗ ⟨𝒪(E), L⟩)`, i.e. `⟨L, N⟩ ⊗ ⟨N, L⟩` as on the
determinant side (`mDetMul`). It uses D3's additivity in `D` (`pairingAdd`) and
multiplicativity in the bundle (`pairingMul`). -/
def mPairMul (D E : EffDiv R A0) (L N LN ω : CBun R A0 A1) (ι : LN.M0 ≃ₗ[A0] L.M0 ⊗[A0] N.M0) :
    mPair (D.add E) LN ω ≃ₗ[R] (mPair D L ω ⊗[R] mPair E N ω) ⊗[R] (NP D N ⊗[R] NP E L) :=
  (LinearEquiv.arrowCongr (npAdd D E ω)
      ((npAdd D E LN).trans (TensorProduct.congr (npMul D L N LN ι)
        ((npMul E L N LN ι).trans (TensorProduct.comm R _ _))))).trans
    ((homTensorInv (NP D ω) (NP E ω) (NP D L ⊗[R] NP D N) (NP E N ⊗[R] NP E L)).symm.trans
      ((TensorProduct.congr (homTensorRight (A := NP D ω) (P := NP D L) (Q := NP D N))
          (homTensorRight (A := NP E ω) (P := NP E N) (Q := NP E L))).trans
        (TensorProduct.tensorTensorTensorComm R (mPair D L ω) (NP D N) (mPair E N ω) (NP E L))))

end ArithCoh.Deligne
