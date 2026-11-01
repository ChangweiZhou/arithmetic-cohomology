module

public import RequestProject.Theta.Core.Marking
public import RequestProject.Theta.Core.Theta

/-!
# T0 `Statements.lean`: the frozen statements of the theta package (Props only)

Vendored interface (byte-identical, `origin/jorgenson/branch` commit
`8d3760cf7fdd46379347272ee126de1cbab99e35`, owned by the Jorgenson session):

| path | git blob |
|---|---|
| `RequestProject/Jorgenson/Surface/HolAtlasCore.lean` (sha256 `cd2c2b1924b36fa9…`) | `b871d5562c04bad0c5700374b9e92047c0d8f480` |
| `RequestProject/Jorgenson/Degeneration/ConformalAtlasMetric.lean` | `b3d00abe295181c218cf8d7e0d3c2be763458996` |
| `RequestProject/Jorgenson/Degeneration/SurfaceDifferentials.lean` | `4d8aa28d6f7a81f356d3439991a26e308285838e` |
| `RequestProject/Jorgenson/Degeneration/SurfacePeriodBounds.lean` | `8ed8a55ee6b2240b2c161a30e5bbc4aa5c4ff591` |
| `RequestProject/Jorgenson/Degeneration/SurfaceChartChains.lean` | `f0910d1432aa2bcc11c03503de9f097b09c3f812` |
| `RequestProject/Jorgenson/Surface/AtlasPort/Core.lean` | `5589b605473f1b4d0590e6dfc7847a5e6798710c` |

`IsSiegel`, `riemannTheta`, `HalfChar` and `HalfChar.theta` come from
`RequestProject/Theta/Core/Theta.lean` and are not redefined.

* (b) `NormalizedBasisExists`, `RiemannBilinear`;
* (d) `GenusEqMarkingCard`;
* (c) spin, at universe 0: `SpinData` (`L ⊗ L ≅ K` for a line cocycle), `SpinLiftPeriodic`,
  `spinQuadraticOf`, `spinQuadratic` (monodromy of the square-root lift of the velocity along an
  immersed loop), `IsSpinCharacteristic`, `SpinThetaVanishing`.

These are statements; they are proved in later milestones (T4, T5, T10, T11).
-/

@[expose] public noncomputable section

open Set Complex
open scoped ComplexOrder

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

universe u w

section General

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- (b) The marking admits an A-normalised basis-candidate of holomorphic forms. -/
def NormalizedBasisExists (m : SymplecticMarking S κ) : Prop :=
  ∃ Ω, IsNormalizedPeriodMatrix S m Ω

/-- (b) Riemann's bilinear relations: the normalised period matrix exists and lies in the Siegel
upper half space. -/
def RiemannBilinear (m : SymplecticMarking S κ) : Prop :=
  NormalizedBasisExists S m ∧ IsSiegel (periodMatrix S m)

/-- (d) The genus equals the rank of the marking. -/
def GenusEqMarkingCard (_m : SymplecticMarking S κ) : Prop := genus S = Fintype.card κ

theorem periodMatrix_spec_of_normalizedBasisExists (m : SymplecticMarking S κ)
    (h : NormalizedBasisExists S m) : IsNormalizedPeriodMatrix S m (periodMatrix S m) :=
  periodMatrix_spec S m h

theorem RiemannBilinear.isSiegel {m : SymplecticMarking S κ} (h : RiemannBilinear S m) :
    IsSiegel (periodMatrix S m) := h.2

end General

/-! ### Spin structures and the spin characteristic (universe 0) -/

section Spin

variable {M : Type} [TopologicalSpace M] (S : FiniteHolAtlas.{0} M)

/-- (c) A spin structure on the line cocycle `c`: an isomorphism `L ⊗ L ≅ K`, given by a
nowhere-vanishing holomorphic `h` with `hᵢ cᵢⱼ² = Kᵢⱼ · (hⱼ ∘ transition)` (so `t ↦ h t²` sends
sections of `L` to sections of `K`). -/
def SpinData (c : LineCocycle S) : Prop :=
  ∃ h : S.ι → ℂ → ℂ,
    (∀ i, DifferentiableOn ℂ (h i) (S.chart i).target ∧ ∀ z ∈ (S.chart i).target, h i z ≠ 0) ∧
    ∀ i j z, z ∈ (transition S.chart i j).source →
      h i z * c.coeff i j z ^ 2 = (canonicalCocycle S).coeff i j z * h j (transition S.chart i j z)

/-- The square-root lift along the immersed loop `γ` is periodic: there is a continuous lift
`u` of `L` along `γ` (glued by `c` at every join) with `h · u² · γ' > 0` on every segment, which
returns to itself across the seam. (Any two such lifts differ by a global sign, so either all of
them are periodic or all are anti-periodic.) -/
def SpinLiftPeriodic (c : LineCocycle S) (h : S.ι → ℂ → ℂ) (γ : ImmersedLoop S) : Prop :=
  ∃ u : Fin (γ.len + 1) → ℝ → ℂ,
    (∀ k, ContinuousOn (u k) (Icc (0 : ℝ) 1)) ∧
    (∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < h (γ.chain.index k) (γ.chain.curve k t) * u k t ^ 2 * deriv (γ.chain.curve k) t) ∧
    (∀ k : Fin γ.len, u k.castSucc 1 =
      c.coeff (γ.chain.index k.castSucc) (γ.chain.index k.succ) (γ.chain.curve k.castSucc 1) *
        u k.succ 0) ∧
    u (Fin.last γ.len) 1 =
      c.coeff (γ.chain.index (Fin.last γ.len)) (γ.chain.index 0)
        (γ.chain.curve (Fin.last γ.len) 1) * u 0 0

open scoped Classical in
/-- The spin quadratic value for a given isomorphism `h`: `1` iff the square-root lift of the
velocity is periodic. -/
def spinQuadraticOf (c : LineCocycle S) (h : S.ι → ℂ → ℂ) (γ : ImmersedLoop S) : ZMod 2 :=
  if SpinLiftPeriodic S c h γ then 1 else 0

/-- The spin quadratic form `q(γ) ∈ ℤ/2` of the spin structure `hc` (using the chosen `h`; on a
compact connected surface `h` is unique up to a constant, which does not change `q`). -/
def spinQuadratic (c : LineCocycle S) (hc : SpinData S c) (γ : ImmersedLoop S) : ZMod 2 :=
  spinQuadraticOf S c hc.choose γ

variable {κ : Type w} [Fintype κ]

/-- The half-integral characteristic of the spin structure with respect to the marking:
`ε = (q(aᵢ))ᵢ`, `ε' = (q(bᵢ))ᵢ`. The marking loops are embedded and C¹ by definition. -/
def IsSpinCharacteristic (m : SymplecticMarking S κ) (c : LineCocycle S) (hc : SpinData S c)
    (ε : HalfChar κ) : Prop :=
  ε = (fun i => spinQuadratic S c hc (m.a i).toImmersedLoop,
    fun i => spinQuadratic S c hc (m.b i).toImmersedLoop)

/-- (c) Riemann's vanishing theorem in spin form: `h⁰(L) = 0` iff the theta constant with the
spin characteristic of `L` does not vanish. -/
def SpinThetaVanishing [DecidableEq κ] (m : SymplecticMarking S κ) (c : LineCocycle S)
    (hc : SpinData S c) : Prop :=
  ∀ ε : HalfChar κ, IsSpinCharacteristic S m c hc ε →
    (c.h0 = 0 ↔ ε.theta (periodMatrix S m) 0 ≠ 0)

theorem isSpinCharacteristic_iff (m : SymplecticMarking S κ) (c : LineCocycle S)
    (hc : SpinData S c) (ε : HalfChar κ) :
    IsSpinCharacteristic S m c hc ε ↔
      ε = (fun i => spinQuadratic S c hc (m.a i).toImmersedLoop,
        fun i => spinQuadratic S c hc (m.b i).toImmersedLoop) := Iff.rfl

/-- The spin characteristic of `hc` with respect to `m` exists and is unique. -/
theorem existsUnique_isSpinCharacteristic (m : SymplecticMarking S κ) (c : LineCocycle S)
    (hc : SpinData S c) : ∃! ε : HalfChar κ, IsSpinCharacteristic S m c hc ε :=
  ⟨_, rfl, fun _ h => h⟩

end Spin

end ArithCoh.Theta
