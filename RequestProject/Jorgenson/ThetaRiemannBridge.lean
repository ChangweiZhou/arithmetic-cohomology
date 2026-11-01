module

public import RequestProject.Theta.Support.RiemannAssembly
public import RequestProject.Theta.Analytic.Characteristic
public import RequestProject.Theta.Surface.MarkingChainCompat

/-!
# From Riemann's theorem to the spin form of Riemann vanishing (C5 reduction, generic part)

The theta package's `ArithCoh.Theta.SpinThetaVanishing S m c hc` asserts, for the spin
characteristic `ε` of the spin structure `hc` (of the line cocycle `c`) with respect to the
symplectic marking `m`,

  `c.h0 = 0 ↔ θ[ε](0, Ω) ≠ 0`.

Riemann's theorem is now proved for every non-degenerate chain marking in positive genus
(`ArithCoh.Theta.NondegChainMarking.riemann_theorem_const`: `Θ = W_{g−1} + κ₀`). This file
removes the theta function from that statement:

* `halfChar_theta_zero_ne_zero_iff`: `θ[ε](0, Ω) ≠ 0 ↔ θ(Ω·ε/2 + ε'/2, Ω) ≠ 0` (Ω symmetric);
* `halfChar_theta_isEmpty`: in genus `0` (empty marking) `θ[ε](0, Ω) = 1`;
* `theta_ne_zero_iff_not_spinPointOnW`: for a symplectic marking of rank `genus S > 0`,
  `θ[ε](0, Ω) ≠ 0 ↔ ¬ SpinPointOnW m hm p₀ ε`, where `SpinPointOnW m hm p₀ ε` says that the
  half period `[Ω·ε/2 + ε'/2] ∈ Jac` is `AJ_{p₀}(P₁ + … + P_{g−1}) + κ₀(p₀)` for some points
  (Riemann's theorem, proved);
* `SpinPicVanishing` (theta-free residual) and `spinPicVanishing_iff_spinThetaVanishing`: in
  positive genus, `SpinThetaVanishing ↔ SpinPicVanishing`;
* the two **one-directional** residuals actually consumed by M0v2:
  - `BaseSpinPointOffW` (`0 < genus → [ε] ∉ W_{g−1} + κ₀`), which with `h⁰ = 0` gives
    `SpinThetaVanishing` (`spinThetaVanishing_of_offW`; genus 0 is handled by
    `halfChar_theta_isEmpty`);
  - `SpinPicNoSection` (`[ε] ∉ W_{g−1} + κ₀ → h⁰ = 0`), which with `θ[ε](0) ≠ 0` at the spin
    characteristic gives `SpinThetaVanishing` (`spinThetaVanishing_of_noSection`);
  and the converses (`baseSpinPointOffW_of_spinThetaVanishing`,
  `spinPicNoSection_of_spinThetaVanishing`), so the residuals are implied by the old C5 fields.

Classically, the residual is the identification of the spin bundle `L` (with `L² = K`) as the
point `[Ω·ε/2 + ε'/2] − κ` of `Pic_{g−1} ≅ Jac` (Riemann's theta characteristic / Johnson's
quadratic form), together with Abel's theorem `h⁰(L) ≥ 1 ↔ L ≅ O(D)`, `D ≥ 0`; it no longer
mentions theta functions.
-/

@[expose] public noncomputable section

open Set Complex Matrix

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ThetaRiemannBridge

open ArithCoh.Theta ArithCoh.Jorgenson.Surface

/-! ### Theta constants with half characteristics -/

section Theta

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The half period `Ω·(ε/2) + ε'/2` of a half-integral characteristic. -/
def halfPeriod (Ω : Matrix κ κ ℂ) (ε : HalfChar κ) : κ → ℂ :=
  Ω *ᵥ realVec (fun i => ((ε.1 i).val : ℝ) / 2) + realVec (fun i => ((ε.2 i).val : ℝ) / 2)

/-- `θ[ε](0, Ω) ≠ 0 ↔ θ(Ω·ε/2 + ε'/2, Ω) ≠ 0` for symmetric `Ω`. -/
theorem halfChar_theta_zero_ne_zero_iff {Ω : Matrix κ κ ℂ} (hΩ : Ω.IsSymm) (ε : HalfChar κ) :
    ε.theta Ω 0 ≠ 0 ↔ riemannTheta Ω (halfPeriod Ω ε) ≠ 0 := by
  rw [HalfChar.theta, thetaChar_eq_shift hΩ, zero_add, zero_add, halfPeriod]
  exact ⟨fun h => (mul_ne_zero_iff.mp h).2,
    fun h => mul_ne_zero (Complex.exp_ne_zero _) h⟩

/-- In genus `0` (empty index type) every theta constant is `1`. -/
theorem halfChar_theta_isEmpty [IsEmpty κ] (Ω : Matrix κ κ ℂ) (ε : HalfChar κ) :
    ε.theta Ω 0 = 1 := by
  rw [HalfChar.theta, thetaChar, tsum_eq_single (0 : κ → ℤ) (fun n hn => absurd
    (funext fun i => isEmptyElim i) hn)]
  simp [thetaQuad, thetaPair]

end Theta

/-! ### Riemann's theorem applied to the half period -/

section Riemann

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  {S : FiniteHolAtlas.{0} M} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The spin point lies on `W_{g−1} + κ₀`**: the half period `[Ω·ε/2 + ε'/2] ∈ Jac` is
`AJ_{p₀}(P₁) + … + AJ_{p₀}(P_{g−1}) + κ₀(p₀)` for some points `P_j` (`κ₀` the vector of Riemann
constants of the non-degenerate chain marking `m.toNondegChainMarking hm`). -/
def SpinPointOnW (m : SymplecticMarking S κ) (hm : GenusEqMarkingCard S m) (p₀ : M)
    (ε : HalfChar κ) : Prop :=
  ∃ P : Fin (genus S - 1) → M,
    Jac.mk _ (halfPeriod (periodMatrix S m) ε) =
      (m.toNondegChainMarking hm).ajSum p₀ P + (m.toNondegChainMarking hm).riemannConst₀ p₀

/-- **Riemann's theorem at the half period.** In positive genus,
`θ[ε](0, Ω) ≠ 0 ↔ [Ω·ε/2 + ε'/2] ∉ W_{g−1} + κ₀`. -/
theorem theta_ne_zero_iff_not_spinPointOnW (m : SymplecticMarking S κ)
    (hm : GenusEqMarkingCard S m) (p₀ : M) (hg : 0 < genus S) (ε : HalfChar κ) :
    ε.theta (periodMatrix S m) 0 ≠ 0 ↔ ¬ SpinPointOnW m hm p₀ ε := by
  have hsymm : (periodMatrix S m).IsSymm := (m.toNondegChainMarking hm).isSiegel.1
  rw [halfChar_theta_zero_ne_zero_iff hsymm, SpinPointOnW, not_iff_not,
    ← mk_mem_thetaDivisor_iff hsymm]
  exact NondegChainMarking.riemann_theorem_const (m.toNondegChainMarking hm) p₀ hg _


/-- **The theta-free residual of the spin Riemann vanishing** (full form): for some base point
`p₀`, at the spin characteristic `ε`, `h⁰(L) = 0 ↔ [Ω·ε/2 + ε'/2] ∉ W_{g−1} + κ₀`. -/
def SpinPicVanishing (m : SymplecticMarking S κ) (hm : GenusEqMarkingCard S m)
    (c : LineCocycle S) (hc : SpinData S c) : Prop :=
  ∃ p₀ : M, ∀ ε : HalfChar κ, IsSpinCharacteristic S m c hc ε →
    (c.h0 = 0 ↔ ¬ SpinPointOnW m hm p₀ ε)

/-- `SpinPicVanishing → SpinThetaVanishing` in positive genus (Riemann's theorem). -/
theorem spinThetaVanishing_of_spinPicVanishing (m : SymplecticMarking S κ)
    (hm : GenusEqMarkingCard S m) (hg : 0 < genus S) (c : LineCocycle S) (hc : SpinData S c)
    (hR : SpinPicVanishing m hm c hc) : SpinThetaVanishing S m c hc := by
  obtain ⟨p₀, hp⟩ := hR
  intro ε hε
  rw [theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg ε]
  exact hp ε hε

/-- **Equivalence** of the theta-free residual and `SpinThetaVanishing`, in positive genus. -/
theorem spinPicVanishing_iff_spinThetaVanishing [Nonempty M] (m : SymplecticMarking S κ)
    (hm : GenusEqMarkingCard S m) (hg : 0 < genus S) (c : LineCocycle S) (hc : SpinData S c) :
    SpinPicVanishing m hm c hc ↔ SpinThetaVanishing S m c hc := by
  refine ⟨spinThetaVanishing_of_spinPicVanishing m hm hg c hc, fun hV => ?_⟩
  obtain ⟨p₀⟩ := ‹Nonempty M›
  refine ⟨p₀, fun ε hε => ?_⟩
  rw [← theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg ε]
  exact hV ε hε

/-! #### The one-directional residuals used by M0v2 -/

/-- **Base residual** (direction `h⁰ = 0 ⇒ θ ≠ 0`, theta-free): in positive genus, for some base
point, the spin point `[Ω·ε/2 + ε'/2]` is **not** on `W_{g−1} + κ₀`. -/
def BaseSpinPointOffW (m : SymplecticMarking S κ) (hm : GenusEqMarkingCard S m)
    (c : LineCocycle S) (hc : SpinData S c) : Prop :=
  0 < genus S → ∃ p₀ : M, ∀ ε : HalfChar κ, IsSpinCharacteristic S m c hc ε →
    ¬ SpinPointOnW m hm p₀ ε

/-- **`SpinThetaVanishing` on a base without harmonic spinors**, from the base residual (and, in
genus 0, for free). -/
theorem spinThetaVanishing_of_offW (m : SymplecticMarking S κ) (hm : GenusEqMarkingCard S m)
    (c : LineCocycle S) (hc : SpinData S c) (h0 : c.h0 = 0)
    (hR : BaseSpinPointOffW m hm c hc) : SpinThetaVanishing S m c hc := by
  intro ε hε
  refine iff_of_true h0 ?_
  rcases Nat.eq_zero_or_pos (genus S) with hg | hg
  · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 (hm.symm.trans hg)
    rw [halfChar_theta_isEmpty]
    exact one_ne_zero
  · obtain ⟨p₀, hp⟩ := hR hg
    exact (theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg ε).mpr (hp ε hε)

/-- The base residual follows from the old C5 field (with `h⁰ = 0`). -/
theorem baseSpinPointOffW_of_spinThetaVanishing [Nonempty M] (m : SymplecticMarking S κ)
    (hm : GenusEqMarkingCard S m) (c : LineCocycle S) (hc : SpinData S c) (h0 : c.h0 = 0)
    (hV : SpinThetaVanishing S m c hc) : BaseSpinPointOffW m hm c hc := by
  intro hg
  obtain ⟨p₀⟩ := ‹Nonempty M›
  exact ⟨p₀, fun ε hε =>
    (theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg ε).mp ((hV ε hε).mp h0)⟩

/-- **Fibre residual** (direction `θ ≠ 0 ⇒ h⁰ = 0`, theta-free): for some base point, if the spin
point `[Ω·ε/2 + ε'/2]` is not on `W_{g−1} + κ₀` then `h⁰(L) = 0`. -/
def SpinPicNoSection (m : SymplecticMarking S κ) (hm : GenusEqMarkingCard S m)
    (c : LineCocycle S) (hc : SpinData S c) : Prop :=
  ∃ p₀ : M, ∀ ε : HalfChar κ, IsSpinCharacteristic S m c hc ε →
    ¬ SpinPointOnW m hm p₀ ε → c.h0 = 0

/-- **`SpinThetaVanishing` where the spin theta constant is known not to vanish**, from the fibre
residual (Riemann's theorem). -/
theorem spinThetaVanishing_of_noSection (m : SymplecticMarking S κ)
    (hm : GenusEqMarkingCard S m) (hg : 0 < genus S) (c : LineCocycle S) (hc : SpinData S c)
    (hθ : ∀ ε : HalfChar κ, IsSpinCharacteristic S m c hc ε →
      ε.theta (periodMatrix S m) 0 ≠ 0)
    (hR : SpinPicNoSection m hm c hc) : SpinThetaVanishing S m c hc := by
  obtain ⟨p₀, hp⟩ := hR
  intro ε hε
  refine iff_of_true ?_ (hθ ε hε)
  exact hp ε hε ((theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg ε).mp (hθ ε hε))

/-- The fibre residual follows from the old C5 field. -/
theorem spinPicNoSection_of_spinThetaVanishing [Nonempty M] (m : SymplecticMarking S κ)
    (hm : GenusEqMarkingCard S m) (hg : 0 < genus S) (c : LineCocycle S) (hc : SpinData S c)
    (hV : SpinThetaVanishing S m c hc) : SpinPicNoSection m hm c hc := by
  obtain ⟨p₀⟩ := ‹Nonempty M›
  exact ⟨p₀, fun ε hε hW =>
    (hV ε hε).mpr ((theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg ε).mpr hW)⟩

end Riemann

end ArithCoh.Jorgenson.ThetaRiemannBridge
