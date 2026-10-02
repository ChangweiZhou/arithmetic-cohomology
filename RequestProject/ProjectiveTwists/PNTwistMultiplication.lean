module

public import RequestProject.ProjectiveTwists.PNTwistSections

/-!
# Section multiplication and local duality for the existing projective twists

Adapted from Aristotle's RequestProject/PNTwist/Multiplication.lean in the
2026-10-01 archive "358e1428-5d94-4cbc-acb8-d1514de27bae-aristotle (8).tar.gz".
Original source SHA-256:
375e1749e910ad51ff04641058bc7bc8f7c3cb06215813f7f2af2b3edf51afbe.

This adapter retains the existing ChartCocycle, chartModule, PNTwist and actual
localizedDegree construction. It introduces no alternate projective-space or
twisting-sheaf definition. These are section-level multiplication and local
perfect-pairing results; no sheaf tensor-product construction is asserted.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial HomogeneousLocalization
open ArithCoh.ProjectiveTwists

namespace ArithCoh.Geom

universe u
variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
  {g g' g'' : ChartCocycle U}
  (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)

/-- Componentwise multiplication for the already-constructed compatible tuples. -/
def chartSecMul {W : X.Opens} (s : ChartSec U g W) (t : ChartSec U g' W) :
    ChartSec U g'' W :=
  ⟨fun i => s.1 i * t.1 i, by
    intro i j
    change resO _ (s.1 i * t.1 i) =
      resO _ (g''.transition i j) * resO _ (s.1 j * t.1 j)
    rw [map_mul, hg, map_mul, map_mul, s.compat i j, t.compat i j]
    ring⟩

@[simp] lemma chartSecMul_apply {W : X.Opens} (s : ChartSec U g W)
    (t : ChartSec U g' W) (i : ι) : (chartSecMul hg s t).1 i = s.1 i * t.1 i := rfl

/-- The componentwise product is bilinear over the actual structure-section ring. -/
def chartSecMulLinear (W : X.Opens) :
    ChartSec U g W →ₗ[Γ(X, W)] ChartSec U g' W →ₗ[Γ(X, W)] ChartSec U g'' W :=
  LinearMap.mk₂ _ (chartSecMul hg)
    (fun s s' t => ChartSec.ext' fun i => by
      change (s.1 i + s'.1 i) * t.1 i = s.1 i * t.1 i + s'.1 i * t.1 i
      exact add_mul _ _ _)
    (fun r s t => ChartSec.ext' fun i => by
      change (resO inf_le_left r * s.1 i) * t.1 i =
        resO inf_le_left r * (s.1 i * t.1 i)
      exact mul_assoc _ _ _)
    (fun s t t' => ChartSec.ext' fun i => by
      change s.1 i * (t.1 i + t'.1 i) = s.1 i * t.1 i + s.1 i * t'.1 i
      exact mul_add _ _ _)
    (fun r s t => ChartSec.ext' fun i => by
      change s.1 i * (resO inf_le_left r * t.1 i) =
        resO inf_le_left r * (s.1 i * t.1 i)
      ring)

lemma chartSecMul_res {W W' : X.Opens} (h : W' ≤ W)
    (s : ChartSec U g W) (t : ChartSec U g' W) :
    chartRes h (chartSecMul hg s t) = chartSecMul hg (chartRes h s) (chartRes h t) := by
  apply ChartSec.ext'
  intro i
  change resO _ (s.1 i * t.1 i) = resO _ (s.1 i) * resO _ (t.1 i)
  exact map_mul _ _ _

end ArithCoh.Geom

namespace ArithCoh.Projective

open ArithCoh.Geom
variable (R : Type) [CommRing R] (N : ℕ)

lemma coordinatePowerCocycle_add (n m : ℤ) (i j : Fin (N + 1)) :
    (coordinatePowerCocycle R N (n + m)).transition i j =
      (coordinatePowerCocycle R N n).transition i j *
        (coordinatePowerCocycle R N m).transition i j := by
  simp only [coordinatePowerCocycle, zpow_add, Units.val_mul]

lemma coordinatePowerCocycle_add_eq {n m k : ℤ} (hk : n + m = k) (i j : Fin (N + 1)) :
    (coordinatePowerCocycle R N k).transition i j =
      (coordinatePowerCocycle R N n).transition i j *
        (coordinatePowerCocycle R N m).transition i j := by
  subst k
  exact coordinatePowerCocycle_add R N n m i j

/-- Multiplication O(n)(W) × O(m)(W) → O(k)(W), for n + m = k. -/
def PNTwist_mul {n m k : ℤ} (hk : n + m = k) (W : (space R N).Opens) :
    Γ(PNTwist R N n, W) →ₗ[Γ(space R N, W)]
      Γ(PNTwist R N m, W) →ₗ[Γ(space R N, W)] Γ(PNTwist R N k, W) :=
  chartSecMulLinear (coordinatePowerCocycle_add_eq R N hk) W

/-- Multiplication uses the same actual local frames as the principal section theorem. -/
theorem twistChartSections_mul {n m k : ℤ} (hk : n + m = k) (i : Fin (N + 1))
    {W : (space R N).Opens} (hW : W ≤ standardOpen R N i)
    (s : Γ(PNTwist R N n, W)) (t : Γ(PNTwist R N m, W)) :
    twistChartSections R N k i hW (PNTwist_mul R N hk W s t) =
      twistChartSections R N n i hW s * twistChartSections R N m i hW t := by
  change resO (le_inf le_rfl hW) (s.1 i * t.1 i) =
    resO (le_inf le_rfl hW) (s.1 i) * resO (le_inf le_rfl hW) (t.1 i)
  exact map_mul _ _ _

/-- Multiplication commutes with the genuine sheaf restriction maps. -/
theorem PNTwist_mul_res {n m k : ℤ} (hk : n + m = k)
    {W W' : (space R N).Opens} (h : W' ≤ W)
    (s : Γ(PNTwist R N n, W)) (t : Γ(PNTwist R N m, W)) :
    (PNTwist R N k).presheaf.map (homOfLE h).op (PNTwist_mul R N hk W s t) =
      PNTwist_mul R N hk W'
        ((PNTwist R N n).presheaf.map (homOfLE h).op s)
        ((PNTwist R N m).presheaf.map (homOfLE h).op t) :=
  chartSecMul_res (coordinatePowerCocycle_add_eq R N hk) h s t

/-- Degree-zero coordinates of a product are the product of the coordinates. -/
theorem twistSectionToAway_mul {n m k : ℤ} (hk : n + m = k) (i : Fin (N + 1))
    (f : MvPolynomial (Fin (N + 1)) R) {d : ℕ} (hf : f ∈ grading R N d) (hd : 0 < d)
    (hi : Proj.basicOpen (grading R N) f ≤ standardOpen R N i)
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) f))
    (t : Γ(PNTwist R N m, Proj.basicOpen (grading R N) f)) :
    twistSectionToAway R N k i f hf hd hi (PNTwist_mul R N hk _ s t) =
      twistSectionToAway R N n i f hf hd hi s *
        twistSectionToAway R N m i f hf hd hi t := by
  change basicSectionRingEquiv R N f hf hd
    (twistChartSections R N k i hi (PNTwist_mul R N hk _ s t)) =
      basicSectionRingEquiv R N f hf hd (twistChartSections R N n i hi s) *
        basicSectionRingEquiv R N f hf hd (twistChartSections R N m i hi t)
  rw [twistChartSections_mul, map_mul]

/-- Over each chart subopen, multiplication gives the local perfect dual pairing. -/
def PNTwist_localDual (n : ℤ) (i : Fin (N + 1)) {W : (space R N).Opens}
    (hW : W ≤ standardOpen R N i) :
    Γ(PNTwist R N (-n), W) ≃ₗ[Γ(space R N, W)]
      (Γ(PNTwist R N n, W) →ₗ[Γ(space R N, W)] Γ(PNTwist R N 0, W)) :=
  LinearEquiv.ofBijective (PNTwist_mul R N (neg_add_cancel n) W) (by
    set cn := twistChartSections R N n i hW
    set cm := twistChartSections R N (-n) i hW
    set c0 := twistChartSections R N 0 i hW
    have key : ∀ t s, c0 (PNTwist_mul R N (neg_add_cancel n) W t s) = cm t * cn s :=
      fun t s => twistChartSections_mul R N _ i hW t s
    constructor
    · intro t t' htt
      have := congrArg (fun φ => c0 (φ (cn.symm 1))) htt
      simp only [key, LinearEquiv.apply_symm_apply, mul_one] at this
      exact cm.injective this
    · intro ψ
      refine ⟨cm.symm (c0 (ψ (cn.symm 1))), LinearMap.ext fun s => c0.injective ?_⟩
      rw [key, LinearEquiv.apply_symm_apply, mul_comm]
      have hs : s = cn s • cn.symm 1 := by
        apply cn.injective
        rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
      conv_rhs => rw [hs]
      rw [LinearMap.map_smul, LinearEquiv.map_smul, smul_eq_mul])

lemma twistChartSections_localDual (n : ℤ) (i : Fin (N + 1)) {W : (space R N).Opens}
    (hW : W ≤ standardOpen R N i) (t : Γ(PNTwist R N (-n), W))
    (s : Γ(PNTwist R N n, W)) :
    twistChartSections R N 0 i hW (PNTwist_localDual R N n i hW t s) =
      twistChartSections R N (-n) i hW t * twistChartSections R N n i hW s :=
  twistChartSections_mul R N (neg_add_cancel n) i hW t s

end ArithCoh.Projective
