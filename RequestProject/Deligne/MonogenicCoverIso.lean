import RequestProject.Deligne.MonogenicBC
import RequestProject.Deligne.MumfordTheta

/-!
# Isomorphisms of `P1Cover`s; transport of `L_u`, `λ`, `⟨,⟩` (worker D, MG7)

* **`CoverIso C C'`**: `R`-algebra isomorphisms `φ₀, φ₁, φ₀₁` of the charts and the overlap
  intertwining `ρ₀`, `ρ₁`. No coordinates are required.
* `unit φ u = φ₀₁(u)` on transition units (`unit_mul`, `unit_one`).
* `cech_comm`: `φ` is an isomorphism of the Čech complexes of `L_u` and `L_{φ(u)}`.
* **`lamIso φ u : λ(L_u) ≃ λ(L_{φ(u)})`**: `modelIso` of `L_u`'s window model transported by
  `cech_comm` against `L_{φ(u)}`'s. Canonical: `modelIso` is independent of lifts (D1c).
* **`prIso φ a t : ⟨L_a, L_t⟩ ≃ ⟨L_{φa}, L_{φt}⟩`** (`pairDet`, via `arrowCongr` of `lamIso`s and
  `lamOfEq`).
* **`MonoData.bcCoverIso D S : CoverIso (D.cover.baseChange S) (D.bc S).cover`** (MG5's
  `bcIso*`), so C/E's base-change results on `D.cover.baseChange S` land on `(D.bc S).cover`.

**General.** Not proved: functoriality of `lamIso` in `φ` (composition), and compatibility of
`prIso` with `canonBiadd`/`prComm`.
-/

noncomputable section
open TensorProduct
universe u

namespace ArithCoh.Deligne.Mgc

variable {R : Type u} [CommRing R]

/-- **An isomorphism of `P1Cover`s**: `R`-algebra isomorphisms of the two charts and the overlap
intertwining the restrictions. (No compatibility with coordinates is required: `λ` is
model-independent.) -/
structure CoverIso (C C' : P1Cover R) where
  φ0 : C.A0 ≃ₐ[R] C'.A0
  φ1 : C.A1 ≃ₐ[R] C'.A1
  φ01 : C.A01 ≃ₐ[R] C'.A01
  h0 : ∀ a, φ01 (C.ρ0 a) = C'.ρ0 (φ0 a)
  h1 : ∀ c, φ01 (C.ρ1 c) = C'.ρ1 (φ1 c)

namespace CoverIso

variable {C C' : P1Cover R} (φ : CoverIso C C')

/-- Transition units transported: `u ↦ φ₀₁(u)`. -/
def unit (u : C.A01ˣ) : C'.A01ˣ := Units.map φ.φ01.toMonoidHom u

theorem unit_val (u : C.A01ˣ) : (φ.unit u : C'.A01) = φ.φ01 u := rfl

theorem unit_mul (a t : C.A01ˣ) : φ.unit (a * t) = φ.unit a * φ.unit t := map_mul _ a t

theorem unit_one : φ.unit 1 = 1 := map_one _

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

theorem cech_comm (u : C.A01ˣ) :
    φ.φ01.toLinearEquiv.toLinearMap ∘ₗ cech2 (C.L u).r0 (C.L u).r1 =
      cech2 (C'.L (φ.unit u)).r0 (C'.L (φ.unit u)).r1 ∘ₗ
        (φ.φ0.toLinearEquiv.prodCongr φ.φ1.toLinearEquiv).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.prodCongr_apply]
  simp only [AlgEquiv.toLinearEquiv_apply]
  rw [cech2_apply, cech2_apply]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_sub,
    map_mul, φ.h0, φ.h1]
  rfl

/-- **`λ(L_u)` transported along an isomorphism of covers**: `modelIso` between `L_u`'s window
model (composed with the isomorphism of Čech complexes) and `L_{φ(u)}`'s. -/
def lamIso (u : C.A01ˣ) : (C.L u).lam ≃ₗ[R] (C'.L (φ.unit u)).lam :=
  haveI := (C.L u).fP0
  haveI := (C.L u).pP0
  haveI := (C'.L (φ.unit u)).fP0
  haveI := (C'.L (φ.unit u)).pP0
  modelIso ((C.L u).model.comp (isQIso_of_iso _ _ (φ.cech_comm u))) (C'.L (φ.unit u)).model
    (C.L u).hP0 (hasRank_of_basis (Pi.basisFun R _)) (C'.L (φ.unit u)).hP0
    (hasRank_of_basis (Pi.basisFun R _))

/-- **`⟨L_a, L_t⟩ = pairDet` transported**. -/
def prIso (a t : C.A01ˣ) : C.pr a t ≃ₗ[R] C'.pr (φ.unit a) (φ.unit t) :=
  LinearEquiv.arrowCongr (TensorProduct.congr (φ.lamIso a) (φ.lamIso t))
    (TensorProduct.congr ((φ.lamIso (a * t)).trans (C'.lamOfEq (φ.unit_mul a t)))
      ((φ.lamIso 1).trans (C'.lamOfEq φ.unit_one)))

end CoverIso

namespace MonoData

variable (D : MonoData R) (S : Type u) [CommRing S] [Algebra R S] [Nontrivial S]

/-- **The base change of a monogenic cover is the cover of the base-changed polynomials**, as an
isomorphism of `P1Cover`s (MG5's `bcIso*`, `bc_rho0`, `bc_rho1`). -/
def bcCoverIso : CoverIso (D.cover.baseChange S) (D.bc S).cover where
  φ0 := D.bcIso0 S
  φ1 := D.bcIso1 S
  φ01 := D.bcIso01 S
  h0 := D.bc_rho0 S
  h1 := D.bc_rho1 S

end MonoData

end ArithCoh.Deligne.Mgc
