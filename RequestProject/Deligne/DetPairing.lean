import RequestProject.Deligne.DivisorModel
import RequestProject.Deligne.DualRank

/-!
# The Deligne pairing `⟨L, M⟩ = det Rf_*((L − 𝒪)(M − 𝒪))` on two-chart curves (D3b-1)

Over any nontrivial commutative ring `R`; a relative curve with two affine charts, chart rings
`A₀`, `A₁`.

**Line bundles** (`CBun`): chart modules framed on each chart, the overlap with its
restrictions, and a perfect model of the Čech complex. `λ(B) = det Rf_* B` is `lam`.
`CBun.swap` exchanges the charts; `λ` is unchanged (`lam_swap`).

**The determinant cross-effect** (`pairDet`). For four supplied bundles `𝒪`, `L`, `M`, `LM`,
`⟨L, M⟩ := Hom(λL ⊗ λM, λ(LM) ⊗ λ𝒪) = det Rf_*((L − 𝒪) ⊗ (M − 𝒪))`. This is Deligne's (7.3.1)
for the rank-zero virtual bundles `L − 𝒪`, `M − 𝒪`, taken as the definition. It is defined for
**arbitrary** line bundles.
* `pairDetComm`: symmetry.
* `lamCongr`: `λ` of isomorphic bundles, via `modelIso`.

**(7.2.1)** (`pairDetDivisor`): `⟨𝒪(D), M⟩ ≅ N_{D/S}(M|_D)` for `D` a relative effective divisor
in a chart and `M` arbitrary. It uses two divisor steps (`divStep`), the line computation
`pairLines`, and second-slot multiplicativity of the norm (`pairingMul`, D3's `normTensor`,
frame-independent by `normTensor_indep`).

**Biadditivity — the cube** (`pairDetAdd`): `⟨a, b ⊗ 𝒪(E)⟩ ≅ ⟨a, b⟩ ⊗ ⟨a, 𝒪(E)⟩` for
**arbitrary** `a`, `b`. Equivalently, `det Rf_*((a − 𝒪)(b − 𝒪)(𝒪(E) − 𝒪))` is trivial. The
proof uses four divisor steps along `E` and the restriction isomorphism on `E`.
`pairDetAddLeft` is the same statement in the first slot.

**Corollaries.**
* `pairDetDiff`: `⟨M, 𝒪(D − E)⟩ ≅ N_D(M) ⊗ N_E(M)^{-1}`.
* `pairDetTwoCharts`: for `D = D₀ + D₁` meeting both charts,
  `⟨𝒪(D), M⟩ ≅ N_{D₀}(M) ⊗ N_{D₁}(M)`. It uses the cube in the second chart, via swapped
  bundles.

**Reuse.** D4c-4 `divisorDetOfModels`, `twist0`, `cechTw`; D4c-1 `homCancel`,
`homSelfTensor`; D4a `homTensorLine`; D3 `normTensor`, `frameD`, `pairingFrame`; D1c
`modelIso`; D1b `isQIso_of_iso`.
-/

noncomputable section

open TensorProduct Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

/-! ### Line algebra -/

section Lines

variable {R : Type u} [CommRing R]

/-- `Hom(A, C) ⊗ Hom(B, D) ≃ Hom(A ⊗ B, C ⊗ D)` for lines. -/
def homTensorInv (A B C D : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [Module.Invertible R A]
    [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D] :
    (A →ₗ[R] C) ⊗[R] (B →ₗ[R] D) ≃ₗ[R] (A ⊗[R] B →ₗ[R] C ⊗[R] D) :=
  homTensorLine (hasRank_one_of_invertible C) (hasRank_one_of_invertible A)
    (hasRank_one_of_invertible D) (hasRank_one_of_invertible B)

/-- `Hom(A, A) ≃ R` for a line. -/
def endInv (A : Type u) [AddCommGroup A] [Module R A] [Module.Invertible R A] :
    (A →ₗ[R] A) ≃ₗ[R] R :=
  (homInvEquiv A A).trans ((TensorProduct.comm R A (Module.Dual R A)).trans
    (Module.Invertible.linearEquiv R A))

/-- `Hom(Y, X ⊗ Y) ≃ X`. -/
def homRightCancel (X Y : Type u) [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Module.Invertible R Y] : (Y →ₗ[R] X ⊗[R] Y) ≃ₗ[R] X :=
  (LinearEquiv.arrowCongr (LinearEquiv.refl R Y) (TensorProduct.comm R X Y)).trans
    (homSelfTensor (Λ := Y) X).symm

end Lines

/-! ### Line bundles on a two-chart curve -/

section Bundles

variable (R : Type u) [CommRing R] (A0 A1 : Type u) [CommRing A0] [Algebra R A0] [CommRing A1]
  [Algebra R A1]

/-- **A line bundle on a two-chart relative curve**, with chart rings `A₀`, `A₁`:
* chart modules `M₀` (an `A₀`-module) and `M₁` (an `A₁`-module), framed (`fr0`, `fr1`, i.e.
  trivial on each chart);
* the overlap module `M₀₁` with the restrictions `r₀`, `r₁`;
* a perfect model `P = (P⁰ → Rⁿ)` of the Čech complex, `P⁰` of constant rank. -/
structure CBun where
  M0 : Type u
  M1 : Type u
  M01 : Type u
  [iM0 : AddCommGroup M0] [aM0 : Module A0 M0] [mM0 : Module R M0] [tM0 : IsScalarTower R A0 M0]
  [iM1 : AddCommGroup M1] [aM1 : Module A1 M1] [mM1 : Module R M1] [tM1 : IsScalarTower R A1 M1]
  [iM01 : AddCommGroup M01] [mM01 : Module R M01]
  fr0 : A0 ≃ₗ[A0] M0
  fr1 : A1 ≃ₗ[A1] M1
  r0 : M0 →ₗ[R] M01
  r1 : M1 →ₗ[R] M01
  P0 : Type u
  [iP0 : AddCommGroup P0] [mP0 : Module R P0] [fP0 : Module.Finite R P0]
  [pP0 : Module.Projective R P0]
  n : ℕ
  dP : P0 →ₗ[R] (Fin n → R)
  u0 : P0 →ₗ[R] M0 × M1
  u1 : (Fin n → R) →ₗ[R] M01
  model : IsQIso dP (cech2 r0 r1) u0 u1
  p0 : ℕ
  hP0 : HasRank (R := R) P0 p0

attribute [instance] CBun.iM0 CBun.aM0 CBun.mM0 CBun.tM0 CBun.iM1 CBun.aM1 CBun.mM1 CBun.tM1
  CBun.iM01 CBun.mM01 CBun.iP0 CBun.mP0 CBun.fP0 CBun.pP0

variable {R A0 A1}

namespace CBun

/-- **`λ(B) = det Rf_* B`**, on the model. -/
def lam (B : CBun R A0 A1) : Type u := detCx (R := R) B.P0 (Fin B.n → R) B.p0 B.n

instance (B : CBun R A0 A1) : AddCommGroup B.lam :=
  inferInstanceAs (AddCommGroup (detCx (R := R) B.P0 (Fin B.n → R) B.p0 B.n))
instance (B : CBun R A0 A1) : Module R B.lam :=
  inferInstanceAs (Module R (detCx (R := R) B.P0 (Fin B.n → R) B.p0 B.n))

variable [Nontrivial R]

instance (B : CBun R A0 A1) : Module.Invertible R B.lam :=
  haveI := invertible_of_hasRank_one (hasRank_det _ B.hP0)
  haveI := invertible_of_hasRank_one (hasRank_det _ (hasRank_of_basis (Pi.basisFun R (Fin B.n))))
  (invertible_hom (R := R) _ _ : Module.Invertible R (detCx (R := R) B.P0 (Fin B.n → R) B.p0 B.n))

/-- **Swapping the charts.** The model is the same (`λ` is unchanged); the Čech complex changes
sign. -/
def swap (B : CBun R A0 A1) : CBun R A1 A0 where
  M0 := B.M1
  M1 := B.M0
  M01 := B.M01
  fr0 := B.fr1
  fr1 := B.fr0
  r0 := B.r1
  r1 := B.r0
  P0 := B.P0
  n := B.n
  dP := B.dP
  u0 := (LinearEquiv.prodComm R B.M0 B.M1).toLinearMap ∘ₗ B.u0
  u1 := (LinearEquiv.neg R).toLinearMap ∘ₗ B.u1
  model := B.model.comp (isQIso_of_iso (LinearEquiv.prodComm R B.M0 B.M1) (LinearEquiv.neg R)
    (LinearMap.ext fun x => by simp [cech2_apply]))
  p0 := B.p0
  hP0 := B.hP0

lemma lam_swap (B : CBun R A0 A1) : B.swap.lam = B.lam := rfl

end CBun

/-- **`B' = B(−D)`** for a relative effective divisor `D` in the first chart:
`C(B') ≅ C(B(−D))`. -/
structure IsTwist (D : EffDiv R A0) (B B' : CBun R A0 A1) where
  τ0 : (B'.M0 × B'.M1) ≃ₗ[R] (twist0 (R := R) D (M0 := B.M0) × B.M1)
  τ1 : B'.M01 ≃ₗ[R] B.M01
  hτ : τ1.toLinearMap ∘ₗ cech2 B'.r0 B'.r1 = cechTw (R := R) D B.r0 B.r1 ∘ₗ τ0.toLinearMap

variable [Nontrivial R] (D : EffDiv R A0)

/-- The frame of `M|_D`. -/
def frD (B : CBun R A0 A1) : (A0 ⧸ Ideal.span {D.f}) ≃ₗ[R] (A0 ⧸ Ideal.span {D.f}) ⊗[A0] B.M0 :=
  (D.frameD B.fr0).restrictScalars R

instance (B : CBun R A0 A1) : Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] B.M0) :=
  Module.Finite.equiv (frD D B)
instance (B : CBun R A0 A1) : Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] B.M0) :=
  Module.Projective.of_equiv (frD D B)

lemma hasRank_frD (B : CBun R A0 A1) :
    HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] B.M0) D.deg :=
  HasRank.of_equiv (frD D B) D.rank

instance (B : CBun R A0 A1) : Module.Invertible R (D.pairing B.M0) :=
  .congr (D.pairingFrame B.fr0)

/-- **The divisor step (7.2.1)** `λ(B) ≃ λ(B(−D)) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), B⟩)`. -/
def divStep {B B' : CBun R A0 A1} (h : IsTwist D B B') :
    B.lam ≃ₗ[R] B'.lam ⊗[R] (⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f}) ⊗[R] D.pairing B.M0) :=
  divisorDetOfModels D B.r0 B.r1 (Pi.basisFun R (Fin B'.n))
    (B'.model.comp (isQIso_of_iso h.τ0 h.τ1 h.hτ)) B.model B.hP0
    (hasRank_of_basis (Pi.basisFun R _)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))
    (hasRank_frD D B)

end Bundles

/-! ### `⟨𝒪(D), ·⟩` is multiplicative -/

section PairingMul

variable {R : Type u} [CommRing R] {A0 : Type u} [CommRing A0] [Algebra R A0] (D : EffDiv R A0)
  {M M' : Type u} [AddCommGroup M] [Module A0 M] [Module R M] [IsScalarTower R A0 M]
  [AddCommGroup M'] [Module A0 M'] [Module R M'] [IsScalarTower R A0 M']

/-- The norm line along an isomorphism of `𝒪_D`-modules. -/
def normCongr {A N N' : Type u} [CommRing A] [Algebra R A] [AddCommGroup N] [Module A N]
    [Module R N] [IsScalarTower R A N] [AddCommGroup N'] [Module A N'] [Module R N']
    [IsScalarTower R A N'] {k : ℕ} (e : N ≃ₗ[A] N') :
    normLine (R := R) A N k ≃ₗ[R] normLine (R := R) A N' k :=
  LinearEquiv.arrowCongr (LinearEquiv.refl R _)
    (LinearEquiv.ofLinear (exteriorPower.map k (e.restrictScalars R).toLinearMap)
      (exteriorPower.map k (e.restrictScalars R).symm.toLinearMap)
      (by rw [← exteriorPower.map_comp]; simp)
      (by rw [← exteriorPower.map_comp]; simp))

/-- `⟨𝒪(D), M⟩ ≃ ⟨𝒪(D), M'⟩` along `M ≃ M'`. -/
def pairingCongr (e : M ≃ₗ[A0] M') : D.pairing M ≃ₗ[R] D.pairing M' :=
  normCongr (LinearEquiv.baseChange A0 (A0 ⧸ Ideal.span {D.f}) M M' e)

/-- **`⟨𝒪(D), M⟩ ⊗ ⟨𝒪(D), M'⟩ ≃ ⟨𝒪(D), M ⊗ M'⟩`** (second-slot multiplicativity), via frames;
independent of the frames by D3's `normTensor_indep`. -/
def pairingMul (fr : A0 ≃ₗ[A0] M) (fr' : A0 ≃ₗ[A0] M') :
    D.pairing M ⊗[R] D.pairing M' ≃ₗ[R] D.pairing (M ⊗[A0] M') :=
  (normTensor D.rank (D.frameD fr) (D.frameD fr')).trans
    (normCongr (TensorProduct.AlgebraTensorModule.distribBaseChange A0
      (A0 ⧸ Ideal.span {D.f}) M M').symm)

end PairingMul

/-! ### The pairing `⟨L, M⟩ := det Rf_*((L − 𝒪)(M − 𝒪))` -/

section Pairing

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

/-- Algebraic determinant cross-effect of four supplied bundles. Its type does
not identify O with the geometric unit or LM with L tensor M. A geometric
Deligne-pairing consumer must provide those identifications, the actual derived
cohomology comparison, and frame/cover/base-change descent separately. -/
abbrev pairDet (O L M LM : CBun R A0 A1) : Type u := L.lam ⊗[R] M.lam →ₗ[R] LM.lam ⊗[R] O.lam

instance (O L M LM : CBun R A0 A1) : Module.Invertible R (pairDet O L M LM) :=
  invertible_hom (R := R) (L.lam ⊗[R] M.lam) (LM.lam ⊗[R] O.lam)

/-- `λ` of isomorphic bundles: `modelIso` along an isomorphism of Čech complexes. -/
def lamCongr {B B' : CBun R A0 A1} (e0 : (B.M0 × B.M1) ≃ₗ[R] (B'.M0 × B'.M1))
    (e1 : B.M01 ≃ₗ[R] B'.M01)
    (hc : e1.toLinearMap ∘ₗ cech2 B.r0 B.r1 = cech2 B'.r0 B'.r1 ∘ₗ e0.toLinearMap) :
    B.lam ≃ₗ[R] B'.lam :=
  modelIso B.model (B'.model.comp (isQIso_of_iso e0.symm e1.symm (by
      refine LinearMap.ext fun x => ?_
      apply e1.injective
      have := LinearMap.congr_fun hc (e0.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
      exact this.symm)))
    B.hP0 (hasRank_of_basis (Pi.basisFun R _)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))

/-- **Symmetry** `⟨L, M⟩ ≃ ⟨M, L⟩`, from `λ(L ⊗ M) ≃ λ(M ⊗ L)`. -/
def pairDetComm (O L M LM ML : CBun R A0 A1) (e : LM.lam ≃ₗ[R] ML.lam) :
    pairDet O L M LM ≃ₗ[R] pairDet O M L ML :=
  LinearEquiv.arrowCongr (TensorProduct.comm R _ _) (TensorProduct.congr e (LinearEquiv.refl R _))

/-- `(A ⊗ B) ⊗ C ≃ (A ⊗ C) ⊗ B`. -/
def rearr (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] : (A ⊗[R] B) ⊗[R] C ≃ₗ[R] (A ⊗[R] C) ⊗[R] B :=
  (TensorProduct.assoc R A B C).trans ((TensorProduct.congr (LinearEquiv.refl R A)
    (TensorProduct.comm R B C)).trans (TensorProduct.assoc R A C B).symm)

/-- `(A ⊗ B) ⊗ C ≃ (C ⊗ A) ⊗ B`. -/
def rearr' (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] : (A ⊗[R] B) ⊗[R] C ≃ₗ[R] (C ⊗[R] A) ⊗[R] B :=
  (TensorProduct.comm R _ C).trans (TensorProduct.assoc R C A B).symm

/-- **The core line computation.** From `λ(N) ≃ λ(M) ⊗ (X ⊗ P)` and `λ(D) ≃ λ(O) ⊗ (X ⊗ Q)`:
`Hom(λD ⊗ λM, λN ⊗ λO) ≃ Hom(Q, P)`. -/
def pairLines {LO LM LN LD X P Q : Type u} [AddCommGroup LO] [Module R LO] [AddCommGroup LM]
    [Module R LM] [AddCommGroup LN] [Module R LN] [AddCommGroup LD] [Module R LD]
    [AddCommGroup X] [Module R X] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Invertible R LO] [Module.Invertible R LM] [Module.Invertible R X]
    (aN : LN ≃ₗ[R] LM ⊗[R] (X ⊗[R] P)) (aD : LD ≃ₗ[R] LO ⊗[R] (X ⊗[R] Q)) :
    (LD ⊗[R] LM →ₗ[R] LN ⊗[R] LO) ≃ₗ[R] (Q →ₗ[R] P) :=
  (LinearEquiv.arrowCongr ((TensorProduct.congr aD (LinearEquiv.refl R LM)).trans
      (rearr LO (X ⊗[R] Q) LM))
    ((TensorProduct.congr aN (LinearEquiv.refl R LO)).trans (rearr' LM (X ⊗[R] P) LO))).trans
  (((homCancel (Λ := LO ⊗[R] LM) (X ⊗[R] Q) (X ⊗[R] P)).symm).trans
    (homCancel (Λ := X) Q P).symm)

variable (D : EffDiv R A0)

set_option maxHeartbeats 1000000 in
/-- **(7.2.1) in determinant form**: `⟨𝒪(D), M⟩ = det Rf_*((𝒪(D) − 𝒪)(M − 𝒪)) ≅ N_{D/S}(M|_D)`,
for `D` a relative effective divisor in the first chart. Inputs:
* bundles `𝒪`, `𝒪(D)`, `M`, `M(D)`;
* the twists `𝒪(D)(−D) = 𝒪` and `M(D)(−D) = M`;
* `M(D)(U₀) ≅ M(U₀) ⊗ 𝒪(D)(U₀)`. -/
def pairDetDivisor (O OD M MD : CBun R A0 A1) (hD : IsTwist D OD O) (hM : IsTwist D MD M)
    (ι : MD.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD.M0) : pairDet O OD M MD ≃ₗ[R] D.pairing M.M0 :=
  (pairLines (LO := O.lam) (LM := M.lam) (LN := MD.lam) (LD := OD.lam)
    (X := ⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f})) (P := D.pairing MD.M0) (Q := D.pairing OD.M0)
    (divStep D hM) (divStep D hD)).trans
    ((LinearEquiv.arrowCongr (LinearEquiv.refl R _)
      ((pairingCongr D ι).trans (pairingMul D M.fr0 OD.fr0).symm)).trans
      (homRightCancel (R := R) (D.pairing M.M0) (D.pairing OD.M0)))

end Pairing

/-! ### The cube: additivity of `⟨·, ·⟩` -/

section Cube

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

/-- `Hom(N_b, N_{ab}) ≃ Hom(N_𝒪, N_a)` from `N_{ab} ⊗ N_𝒪 ≃ N_a ⊗ N_b`. -/
def cubeSwap {Na Nb Nab No : Type u} [AddCommGroup Na] [Module R Na] [AddCommGroup Nb]
    [Module R Nb] [AddCommGroup Nab] [Module R Nab] [AddCommGroup No] [Module R No]
    [Module.Invertible R Nb] [Module.Invertible R No] (m : Nab ⊗[R] No ≃ₗ[R] Na ⊗[R] Nb) :
    (Nb →ₗ[R] Nab) ≃ₗ[R] (No →ₗ[R] Na) :=
  (homCancel (Λ := No) Nb Nab).trans
    ((LinearEquiv.arrowCongr (TensorProduct.comm R No Nb) (TensorProduct.comm R No Nab)).trans
      ((LinearEquiv.arrowCongr (LinearEquiv.refl R _) (m.trans (TensorProduct.comm R Na Nb))).trans
        (homCancel (Λ := Nb) No Na).symm))

/-- `Hom(λa ⊗ λ(𝒪(E)), λ(a(E)) ⊗ λ𝒪) ≃ Hom(N_𝒪, N_a)`. -/
def cubeRight {La LO LaE LOE X Na No : Type u} [AddCommGroup La] [Module R La]
    [AddCommGroup LO] [Module R LO] [AddCommGroup LaE] [Module R LaE] [AddCommGroup LOE]
    [Module R LOE] [AddCommGroup X] [Module R X] [AddCommGroup Na] [Module R Na]
    [AddCommGroup No] [Module R No] [Module.Invertible R La] [Module.Invertible R LO]
    [Module.Invertible R X]
    (aA : LaE ≃ₗ[R] La ⊗[R] (X ⊗[R] Na)) (aO : LOE ≃ₗ[R] LO ⊗[R] (X ⊗[R] No)) :
    (La ⊗[R] LOE →ₗ[R] LaE ⊗[R] LO) ≃ₗ[R] (No →ₗ[R] Na) :=
  (LinearEquiv.arrowCongr ((TensorProduct.congr (LinearEquiv.refl R La) aO).trans
      (TensorProduct.assoc R La LO (X ⊗[R] No)).symm)
    ((TensorProduct.congr aA (LinearEquiv.refl R LO)).trans (rearr La (X ⊗[R] Na) LO))).trans
  ((homCancel (Λ := La ⊗[R] LO) (X ⊗[R] No) (X ⊗[R] Na)).symm.trans
    (homCancel (Λ := X) No Na).symm)

/-- `Hom(λa ⊗ λ(b(E)), λ(ab(E)) ⊗ λ𝒪) ≃ Hom(λa ⊗ λb, λ(ab) ⊗ λ𝒪) ⊗ Hom(N_b, N_{ab})`. -/
def cubeLeft {La Lb Lab LO LbE LabE X Nb Nab : Type u} [AddCommGroup La] [Module R La]
    [AddCommGroup Lb] [Module R Lb] [AddCommGroup Lab] [Module R Lab] [AddCommGroup LO]
    [Module R LO] [AddCommGroup LbE] [Module R LbE] [AddCommGroup LabE] [Module R LabE]
    [AddCommGroup X] [Module R X] [AddCommGroup Nb] [Module R Nb] [AddCommGroup Nab]
    [Module R Nab] [Module.Invertible R La] [Module.Invertible R Lb] [Module.Invertible R Lab]
    [Module.Invertible R LO] [Module.Invertible R X] [Module.Invertible R Nb]
    [Module.Invertible R Nab]
    (aB : LbE ≃ₗ[R] Lb ⊗[R] (X ⊗[R] Nb)) (aAB : LabE ≃ₗ[R] Lab ⊗[R] (X ⊗[R] Nab)) :
    (La ⊗[R] LbE →ₗ[R] LabE ⊗[R] LO) ≃ₗ[R]
      (La ⊗[R] Lb →ₗ[R] Lab ⊗[R] LO) ⊗[R] (Nb →ₗ[R] Nab) :=
  (LinearEquiv.arrowCongr ((TensorProduct.congr (LinearEquiv.refl R La) aB).trans
      (TensorProduct.assoc R La Lb (X ⊗[R] Nb)).symm)
    ((TensorProduct.congr aAB (LinearEquiv.refl R LO)).trans (rearr Lab (X ⊗[R] Nab) LO))).trans
  ((homTensorInv (La ⊗[R] Lb) (X ⊗[R] Nb) (Lab ⊗[R] LO) (X ⊗[R] Nab)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R _) (homCancel (Λ := X) Nb Nab).symm))

variable (E : EffDiv R A0)

set_option maxHeartbeats 4000000 in
/-- **The cube: additivity of the Deligne pairing in a slot, when a factor is `𝒪(E)`**:
`⟨a, b ⊗ 𝒪(E)⟩ ≃ ⟨a, b⟩ ⊗ ⟨a, 𝒪(E)⟩` for **arbitrary** `a`, `b` and `E` a relative effective
divisor in the first chart. In terms of determinants, `det Rf_*((a−𝒪)(b−𝒪)(𝒪(E)−𝒪))` is trivial.
The inputs are the twists by `E` of `𝒪(E)`, `a(E)`, `b(E)`, `ab(E)`, and
`ab(E)(U₀) ⊗ 𝒪(E)(U₀) ≅ a(E)(U₀) ⊗ b(E)(U₀)`. -/
def pairDetAdd (O a b ab OE aE bE abE : CBun R A0 A1) (hO : IsTwist E OE O)
    (ha : IsTwist E aE a) (hb : IsTwist E bE b) (hab : IsTwist E abE ab)
    (ι : abE.M0 ⊗[A0] OE.M0 ≃ₗ[A0] aE.M0 ⊗[A0] bE.M0) :
    pairDet O a bE abE ≃ₗ[R] pairDet O a b ab ⊗[R] pairDet O a OE aE :=
  (cubeLeft (La := a.lam) (Lb := b.lam) (Lab := ab.lam) (LO := O.lam) (LbE := bE.lam)
      (LabE := abE.lam) (X := ⋀[R]^E.deg (A0 ⧸ Ideal.span {E.f})) (Nb := E.pairing bE.M0)
      (Nab := E.pairing abE.M0) (divStep E hb) (divStep E hab)).trans
    (TensorProduct.congr (LinearEquiv.refl R _)
      ((cubeSwap (Na := E.pairing aE.M0) (Nb := E.pairing bE.M0) (Nab := E.pairing abE.M0)
          (No := E.pairing OE.M0)
          ((pairingMul E abE.fr0 OE.fr0).trans ((pairingCongr E ι).trans
            (pairingMul E aE.fr0 bE.fr0).symm))).trans
        (cubeRight (La := a.lam) (LO := O.lam) (LaE := aE.lam) (LOE := OE.lam)
          (X := ⋀[R]^E.deg (A0 ⧸ Ideal.span {E.f})) (Na := E.pairing aE.M0)
          (No := E.pairing OE.M0) (divStep E ha) (divStep E hO)).symm))

end Cube

/-! ### `𝒪(D − E)` and divisors meeting both charts -/

section Corollaries

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

/-- `Y ≃ Hom(Z, X)` from `X ≃ Y ⊗ Z`. -/
def splitOff {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] [Module.Invertible R Z] (T : X ≃ₗ[R] Y ⊗[R] Z) :
    Y ≃ₗ[R] (Z →ₗ[R] X) :=
  (homRightCancel (R := R) Y Z).symm.trans (LinearEquiv.arrowCongr (LinearEquiv.refl R Z) T.symm)

set_option maxHeartbeats 4000000 in
/-- **`⟨M, 𝒪(D − E)⟩ ≅ N_{D/S}(M) ⊗ N_{E/S}(M)^{-1}`**, for `L = 𝒪(D − E)` with `D`, `E`
relative effective divisors in the first chart and `M` arbitrary. The data say `L ⊗ 𝒪(E) = 𝒪(D)`:
`𝒪(D)(−E) = L` and `M(D)(−E) = M ⊗ L`. The proof is the cube (`pairDetAdd`) and (7.2.1)
(`pairDetDivisor`). -/
def pairDetDiff (D E : EffDiv R A0) (O M L ML OD OE MD ME : CBun R A0 A1)
    (hDO : IsTwist D OD O) (hDM : IsTwist D MD M) (hEO : IsTwist E OE O) (hEM : IsTwist E ME M)
    (hEL : IsTwist E OD L) (hEML : IsTwist E MD ML)
    (ιD : MD.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD.M0) (ιE : ME.M0 ≃ₗ[A0] M.M0 ⊗[A0] OE.M0)
    (ι : MD.M0 ⊗[A0] OE.M0 ≃ₗ[A0] ME.M0 ⊗[A0] OD.M0) :
    pairDet O M L ML ≃ₗ[R] (E.pairing M.M0 →ₗ[R] D.pairing M.M0) :=
  (splitOff (pairDetAdd E O M L ML OE ME OD MD hEO hEM hEL hEML ι)).trans
    (LinearEquiv.arrowCongr
      ((pairDetComm O M OE ME ME (LinearEquiv.refl R _)).trans (pairDetDivisor E O OE M ME hEO hEM ιE))
      ((pairDetComm O M OD MD MD (LinearEquiv.refl R _)).trans (pairDetDivisor D O OD M MD hDO hDM ιD)))

set_option maxHeartbeats 4000000 in
/-- **A divisor meeting both charts**: `D = D₀ + D₁`, `D₀` in the first chart and `D₁` in the
second. Then `⟨𝒪(D), M⟩ ≅ N_{D₀/S}(M) ⊗ N_{D₁/S}(M)`. The data say:
* `𝒪(D)(−D₁) = 𝒪(D₀)` and `M(D)(−D₁) = M(D₀)`, twisting in the second chart;
* the twists of `𝒪(D₀)`, `M(D₀)` by `D₀` and of `𝒪(D₁)`, `M(D₁)` by `D₁`.

The proof is the cube in the second chart (`pairDetAdd` on swapped bundles), symmetry, and
(7.2.1) in each chart. -/
def pairDetTwoCharts (D0 : EffDiv R A0) (D1 : EffDiv R A1)
    (O M OD0 OD1 OD MD0 MD1 MD : CBun R A0 A1)
    (h0O : IsTwist D0 OD0 O) (h0M : IsTwist D0 MD0 M)
    (h1O : IsTwist D1 OD1.swap O.swap) (h1M : IsTwist D1 MD1.swap M.swap)
    (h1D : IsTwist D1 OD.swap OD0.swap) (h1MD : IsTwist D1 MD.swap MD0.swap)
    (ι0 : MD0.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD0.M0) (ι1 : MD1.M1 ≃ₗ[A1] M.M1 ⊗[A1] OD1.M1)
    (ι : MD.M1 ⊗[A1] OD1.M1 ≃ₗ[A1] MD1.M1 ⊗[A1] OD.M1) :
    pairDet O OD M MD ≃ₗ[R] D0.pairing M.M0 ⊗[R] D1.pairing M.M1 :=
  (pairDetComm O OD M MD MD (LinearEquiv.refl R _)).trans
    ((pairDetAdd D1 O.swap M.swap OD0.swap MD0.swap OD1.swap MD1.swap OD.swap MD.swap
        h1O h1M h1D h1MD ι).trans
      (TensorProduct.congr
        ((pairDetComm O M OD0 MD0 MD0 (LinearEquiv.refl R _)).trans
          (pairDetDivisor D0 O OD0 M MD0 h0O h0M ι0))
        ((pairDetComm O.swap M.swap OD1.swap MD1.swap MD1.swap (LinearEquiv.refl R _)).trans
          (pairDetDivisor D1 O.swap OD1.swap M.swap MD1.swap h1O h1M ι1))))

end Corollaries

section FirstSlot

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] (E : EffDiv R A0)

set_option maxHeartbeats 4000000 in
/-- **Additivity in the first slot**: `⟨b ⊗ 𝒪(E), a⟩ ≃ ⟨b, a⟩ ⊗ ⟨𝒪(E), a⟩` for arbitrary `a`,
`b`, by symmetry and the cube. -/
def pairDetAddLeft (O a b ab OE aE bE abE : CBun R A0 A1) (hO : IsTwist E OE O)
    (ha : IsTwist E aE a) (hb : IsTwist E bE b) (hab : IsTwist E abE ab)
    (ι : abE.M0 ⊗[A0] OE.M0 ≃ₗ[A0] aE.M0 ⊗[A0] bE.M0) :
    pairDet O bE a abE ≃ₗ[R] pairDet O b a ab ⊗[R] pairDet O OE a aE :=
  (pairDetComm O bE a abE abE (LinearEquiv.refl R _)).trans
    ((pairDetAdd E O a b ab OE aE bE abE hO ha hb hab ι).trans
      (TensorProduct.congr (pairDetComm O a b ab ab (LinearEquiv.refl R _))
        (pairDetComm O a OE aE aE (LinearEquiv.refl R _))))

end FirstSlot

end ArithCoh.Deligne
