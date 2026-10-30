import RequestProject.Deligne.VecBundle

/-!
# Rank-`r` chart bundles `VBun`; Mumford's universal model for vector bundles (§9 inputs, B1)

* **`VBun R A₀ A₁`**: a vector bundle of rank `r` on a two-chart curve with chart rings `A₀`,
  `A₁`. It is an `RR.RRBunModel` (Čech data plus a perfect model, consumed by the 9.9 assembly
  of `RRChart`) together with chart structures and frames `A₀^r ≅ E(U₀)`, `A₁^r ≅ E(U₁)`.
  This is the rank-`r` analogue of D3b-1's `CBun`; `λ(E) = det Rf_* E` is `RRBunModel.lam`.
* **`CBun.toVBun`**: line bundles are the rank-one case; `λ` is unchanged
  (`CBun.lam_toVBun`, `rfl`).
* **`RRBunModel.ofCech`**: Mumford's lemma (D1d, `exists_universal_model`) applied to the Čech
  complex: over a noetherian ring with connected spectrum, flat Čech data with finite cohomology
  have a perfect model of constant ranks, **universal** (`ofCech_universal`: a
  quasi-isomorphism after every base change). `VBun.ofCech` frames it.

All general (any rank; any nontrivial commutative ring, noetherian and connected for `ofCech`).
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

open RR

/-- **A vector bundle of rank `rk` on a two-chart relative curve** with chart rings `A₀`, `A₁`:
the Čech data and a perfect model (`RRBunModel`), the chart modules being an `A₀`- resp.
`A₁`-module, framed: `A₀^{rk} ≅ E(U₀)`, `A₁^{rk} ≅ E(U₁)`. -/
structure VBun (R : Type u) [CommRing R] (A0 A1 : Type u) [CommRing A0] [Algebra R A0]
    [CommRing A1] [Algebra R A1] extends RRBunModel R where
  [aE0 : Module A0 E0] [tE0 : IsScalarTower R A0 E0]
  [aE1 : Module A1 E1] [tE1 : IsScalarTower R A1 E1]
  fr0 : (Fin rk → A0) ≃ₗ[A0] E0
  fr1 : (Fin rk → A1) ≃ₗ[A1] E1

attribute [instance] VBun.aE0 VBun.tE0 VBun.aE1 VBun.tE1

variable {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1]
  [Algebra R A1]

/-- **A line bundle is a rank-one vector bundle**: `CBun` with `P¹ = Rⁿ`. -/
def CBun.toVBun (B : CBun R A0 A1) : VBun R A0 A1 where
  rk := 1
  E0 := B.M0
  E1 := B.M1
  E01 := B.M01
  r0 := B.r0
  r1 := B.r1
  P0 := B.P0
  P1 := Fin B.n → R
  dP := B.dP
  u0 := B.u0
  u1 := B.u1
  model := B.model
  p0 := B.p0
  p1 := B.n
  hP0 := B.hP0
  hP1 := hasRank_of_basis (Pi.basisFun R (Fin B.n))
  fr0 := (LinearEquiv.funUnique (Fin 1) A0 A0).trans B.fr0
  fr1 := (LinearEquiv.funUnique (Fin 1) A1 A1).trans B.fr1

/-- `λ` of a line bundle is unchanged as a rank-one vector bundle. -/
theorem CBun.lam_toVBun (B : CBun R A0 A1) : B.toVBun.lam = B.lam := rfl

theorem CBun.rk_toVBun (B : CBun R A0 A1) : B.toVBun.rk = 1 := rfl

/-! ### Mumford's universal model -/

section OfCech

variable [Nontrivial R] [IsNoetherianRing R] [ConnectedSpace (PrimeSpectrum R)]
  (rk : ℕ) {E0 E1 E01 : Type u} [AddCommGroup E0] [Module R E0] [AddCommGroup E1] [Module R E1]
  [AddCommGroup E01] [Module R E01] [Module.Flat R E0] [Module.Flat R E1] [Module.Flat R E01]
  (r0 : E0 →ₗ[R] E01) (r1 : E1 →ₗ[R] E01)
  [Module.Finite R (LinearMap.ker (cech2 r0 r1))]
  [Module.Finite R (E01 ⧸ LinearMap.range (cech2 r0 r1))]

/-- **`E` with Mumford's universal model** of its Čech complex (D1d): flat Čech data with
finitely generated cohomology over a noetherian connected base. -/
def RR.RRBunModel.ofCech : RRBunModel R where
  rk := rk
  E0 := E0
  E1 := E1
  E01 := E01
  r0 := r0
  r1 := r1
  P0 := mumP0 (cech2 r0 r1)
  P1 := Fin (mumN (cech2 r0 r1)) → R
  dP := mumD (cech2 r0 r1)
  u0 := mumU0 (cech2 r0 r1)
  u1 := mumF (cech2 r0 r1)
  model := mum_isQIso (cech2 r0 r1)
  p0 := (mumP0_hasRank (cech2 r0 r1)).choose
  p1 := mumN (cech2 r0 r1)
  hP0 := (mumP0_hasRank (cech2 r0 r1)).choose_spec
  hP1 := hasRank_finFun _

/-- **The model of `ofCech` is universal**: it stays a quasi-isomorphism after any base change,
so `RRBunModel.baseChange` applies to it along every `R → S`. -/
theorem RR.RRBunModel.ofCech_universal (S : Type u) [CommRing S] [Algebra R S] :
    IsQIso ((RRBunModel.ofCech rk r0 r1).dP.baseChange S)
      ((cech2 (RRBunModel.ofCech rk r0 r1).r0 (RRBunModel.ofCech rk r0 r1).r1).baseChange S)
      ((RRBunModel.ofCech rk r0 r1).u0.baseChange S)
      ((RRBunModel.ofCech rk r0 r1).u1.baseChange S) :=
  (mum_isQIso (cech2 r0 r1)).baseChange_of_flat S

/-- **A framed rank-`rk` chart bundle with Mumford's universal model.** -/
def VBun.ofCech [Module A0 E0] [IsScalarTower R A0 E0] [Module A1 E1] [IsScalarTower R A1 E1]
    (fr0 : (Fin rk → A0) ≃ₗ[A0] E0) (fr1 : (Fin rk → A1) ≃ₗ[A1] E1) : VBun R A0 A1 :=
  { RRBunModel.ofCech rk r0 r1 with
    aE0 := ‹_›, tE0 := ‹_›, aE1 := ‹_›, tE1 := ‹_›, fr0 := fr0, fr1 := fr1 }

end OfCech

end ArithCoh.Deligne
