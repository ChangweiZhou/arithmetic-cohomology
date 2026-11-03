import RequestProject.Deligne.RRLinePow

/-!
# `I c²` by (9.7.2), the factorization (9.8.1), and Theorem 9.9 as a line assembly

Deligne §9.7 ("another proof of existence") defines
`I c²(v) := det Rf_*((det v − 𝒪) − (v − 𝒪^{rk v}))` (9.7.2). In lines, with `λE = det Rf_* v`,
`λO = det Rf_* 𝒪`, `λD = det Rf_*(det v)`:
`ic2 R λE λO λD r = Hom(Hom(λO^{⊗r}, λE), Hom(λO, λD))` (`redLine`, `detLine`).

* `ic2Factor`, `ic2Factor'`: **(9.8.1)** `λE ≃ λO^{⊗r} ⊗ λ(det v − 𝒪) ⊗ I c²(v)^{-1}`.
* `rr12`, `rr12'`: **Theorem 9.9(iii)**, (9.9.1), from Mumford `μ : λO^{⊗12} ≃ W`
  (`W = ⟨ω,ω⟩`, or `⟨ω,ω⟩ ⊗ 𝒪(Δ)`) and (7.5.1) for `det v`, `ν : λ(det v − 𝒪)^{⊗2} ≃ P`
  (`P = ⟨det v, det v ⊗ ω^{-1}⟩`). Both are explicit inputs.
* `rr2`: **9.9(ii)** (`rk v = 0`); `rr1`: **9.9(i)** (`rk v = 0`, `det v` trivialized).
* `ic2LineTriv`: for a line bundle (`r = 1`, `λD = λE`), `I c²` is canonically trivial.

**Scope.** General: any commutative ring, arbitrary invertible modules, no bases. What is
*not* proved here: the additivity (9.7.9) of `I c²` on extensions and its symmetry sign
(they need the canonical (9.7.4) and §7.3 on actual bundles), Mumford's isomorphism itself,
and (7.5.1) for `det v` beyond the cases supplied by `GeneralVar2`.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R]
  (LE LO LD : Type u) [AddCommGroup LE] [Module R LE] [AddCommGroup LO] [Module R LO]
  [AddCommGroup LD] [Module R LD]
  [Module.Invertible R LE] [Module.Invertible R LO] [Module.Invertible R LD] (r : ℕ)

variable (R) in
/-- `λ(det v − 𝒪) = Hom(λ𝒪, λ(det v))`. -/
abbrev detLine : Type u := LO →ₗ[R] LD

variable (R) in
/-- `λ(v − 𝒪^{rk v}) = Hom(λ𝒪^{⊗ r}, λv)`; `λ(𝒪^r) = λ(𝒪)^{⊗r}` is (9.7.3). -/
abbrev redLine : Type u := ⨂[R]^r LO →ₗ[R] LE

variable (R) in
/-- **(9.7.2)** `I c²(v) := det Rf_*((det v − 𝒪) − (v − 𝒪^{rk v}))`. -/
abbrev ic2 : Type u := redLine R LE LO r →ₗ[R] detLine R LO LD

instance : Module.Invertible R (detLine R LO LD) := invertible_hom _ _
instance : Module.Invertible R (redLine R LE LO r) := invertible_hom _ _
instance : Module.Invertible R (ic2 R LE LO LD r) := invertible_hom _ _

/-- **(9.8.1)** `λ(v) ⊗ I c²(v) ≃ λ(𝒪)^{⊗ rk v} ⊗ λ(det v − 𝒪)`. -/
def ic2Factor : LE ⊗[R] ic2 R LE LO LD r ≃ₗ[R] ⨂[R]^r LO ⊗[R] detLine R LO LD :=
  (TensorProduct.congr (evalEquiv (X := ⨂[R]^r LO) (Y := LE)).symm (LinearEquiv.refl R _)).trans
    <| (TensorProduct.assoc R _ _ _).trans
      (TensorProduct.congr (LinearEquiv.refl R _) evalEquiv)

/-- **(9.8.1)**, in the paper's form `λ(v) ≃ λ(𝒪)^{rk v} ⊗ λ(det v − 𝒪) ⊗ I c²(v)^{-1}`. -/
def ic2Factor' : LE ≃ₗ[R] (⨂[R]^r LO ⊗[R] detLine R LO LD) ⊗[R] Module.Dual R (ic2 R LE LO LD r) :=
  moveRight (ic2Factor LE LO LD r)

variable {LE LO LD}
variable {W P : Type u} [AddCommMonoid W] [Module R W] [AddCommMonoid P] [Module R P]

/-- **Theorem 9.9(iii)**, (9.9.1), product form:
`λ(v)^{12} ⊗ I c²(v)^{12} ≃ ⟨ω,ω⟩^{rk v} ⊗ ⟨det v, det v ⊗ ω^{-1}⟩^6`, from Mumford
`μ : λ(𝒪)^{12} ≃ ⟨ω,ω⟩` and (7.5.1) for `det v`, `ν : λ(det v − 𝒪)^{⊗2} ≃ ⟨det v, det v⊗ω^{-1}⟩`. -/
def rr12 (μ : ⨂[R]^12 LO ≃ₗ[R] W) (ν : detLine R LO LD ⊗[R] detLine R LO LD ≃ₗ[R] P) :
    ⨂[R]^12 LE ⊗[R] ⨂[R]^12 (ic2 R LE LO LD r) ≃ₗ[R] ⨂[R]^r W ⊗[R] ⨂[R]^6 P :=
  (powTensor _ _ 12).symm.trans <| (powCongr 12 (ic2Factor LE LO LD r)).trans <|
    (powTensor _ _ 12).trans <| TensorProduct.congr
      ((powSwap LO 12 r).trans (powCongr r μ))
      ((TensorPower.cast R _ (show 12 = 6 * 2 from rfl)).trans
        ((powDouble _ 6).trans (powCongr 6 ν)))

/-- **Theorem 9.9(iii)**, (9.9.1), literal form with `I c²(v)^{-12}`. -/
def rr12' (μ : ⨂[R]^12 LO ≃ₗ[R] W) (ν : detLine R LO LD ⊗[R] detLine R LO LD ≃ₗ[R] P) :
    ⨂[R]^12 LE ≃ₗ[R] (⨂[R]^r W ⊗[R] ⨂[R]^6 P) ⊗[R] Module.Dual R (⨂[R]^12 (ic2 R LE LO LD r)) :=
  haveI := pow_invertible (R := R) (ic2 R LE LO LD r) 12
  moveRight (Y := ⨂[R]^12 (ic2 R LE LO LD r)) (rr12 r μ ν)

/-- **Theorem 9.9(ii)**, `rk v = 0`: `λ(v)^2 ⊗ I c²(v)^2 ≃ ⟨det v, det v ⊗ ω^{-1}⟩`. -/
def rr2 (ν : detLine R LO LD ⊗[R] detLine R LO LD ≃ₗ[R] P) :
    ⨂[R]^2 LE ⊗[R] ⨂[R]^2 (ic2 R LE LO LD 0) ≃ₗ[R] P :=
  (powTensor _ _ 2).symm.trans <| (powCongr 2 (ic2Factor LE LO LD 0)).trans <|
    (powCongr 2 ((TensorProduct.congr (powZero LO) (LinearEquiv.refl R _)).trans
      (TensorProduct.lid R _))).trans ((powTwo _).trans ν)

/-- **Theorem 9.9(i)**, `rk v = 0`, `det v` trivialized by `τ : λ(det v) ≃ λ(𝒪)`:
`λ(v) ⊗ I c²(v) ≃ R`, i.e. `det Rf_* v ≃ I c²(v)^{-1}`. -/
def rr1 (τ : LD ≃ₗ[R] LO) : LE ⊗[R] ic2 R LE LO LD 0 ≃ₗ[R] R :=
  (ic2Factor LE LO LD 0).trans <| (TensorProduct.congr (powZero LO)
    ((LinearEquiv.arrowCongr (LinearEquiv.refl R LO) τ).trans endEquiv)).trans
    (TensorProduct.lid R R)

variable (LE LO) in
/-- For a line bundle (`rk = 1`, `det L = L`), `I c²(L)` is canonically trivial (9.9, (ii) of 9.1). -/
def ic2LineTriv : ic2 R LE LO LE 1 ≃ₗ[R] R :=
  (LinearEquiv.arrowCongr (LinearEquiv.arrowCongr (powOne LO) (LinearEquiv.refl R LE))
    (LinearEquiv.refl R _)).trans endEquiv

end ArithCoh.Deligne.RR
