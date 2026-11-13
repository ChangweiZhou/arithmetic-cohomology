module

public import RequestProject.Jorgenson.JoLu.ScalarAssembly
public import RequestProject.Jorgenson.JoLu.ScalarSchur

/-!
# R3e wired into the scalar gate: `hzero` from the 2×2 Schur-block data

`ScalarAssembly.ScalarPairResiduals.hzero` asks for `−½ ∫ χ_m − Σ± log vol(m) → 0`, where `χ_m`
is the constant-mode part of the Krein integrand. **`SchurBlockData p Lcap χ`** packages the
hand computation of the plan (`C2_PLAN.md` §4, R3e). For each `m` it gives:

* four functions `dᵢ m` (the determinants of the four 2×2 Schur complements `sᵢ(λ)`);
* `χ_m = ∂_λ Σ± log dᵢ m` on `(0, ∞)`;
* `dᵢ m λ / λ → cᵢ m > 0` as `λ → 0⁺` (one simple zero per surface: the constant mode);
* `Σ± log dᵢ m → ℓ m` as `λ → ∞`;
* `hlim`: `½ (Σ± log cᵢ m − ℓ m) − Σ± log vol(m) → 0` as `m → ∞`. This is the explicit
  residue: `c_{f/c,i} ∝ vol/ℓ²`, plus the neck correction `log((c_{X°} + 2/L)/c_{X°}) → 0`.

**`SchurBlockData.hzero`** proves `hzero` from these data (`ScalarSchur.neg_half_integral_altLogDet`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

namespace ArithCoh.Jorgenson.JoLu.ScalarSchurGate

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu.ScalarSchur ArithCoh.Jorgenson.JoLu.ScalarAssembly

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- `Σ± log dᵢ`. -/
def altLog (d₁ d₀ d₁' d₀' : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log (d₁ x) - Real.log (d₀ x) - Real.log (d₁' x) + Real.log (d₀' x)

/-- **The 2×2 constant-mode Schur-block data of a scalar pair** (R3e, part `C`). -/
structure SchurBlockData (Lcap : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) where
  d₁ : ℕ → ℝ → ℝ
  d₀ : ℕ → ℝ → ℝ
  d₁' : ℕ → ℝ → ℝ
  d₀' : ℕ → ℝ → ℝ
  c₁ : ℕ → ℝ
  c₀ : ℕ → ℝ
  c₁' : ℕ → ℝ
  c₀' : ℕ → ℝ
  ℓ : ℕ → ℝ
  hc₁ : ∀ m, 0 < c₁ m
  hc₀ : ∀ m, 0 < c₀ m
  hc₁' : ∀ m, 0 < c₁' m
  hc₀' : ∀ m, 0 < c₀' m
  hderiv : ∀ m, ∀ x ∈ Ioi (0 : ℝ),
    HasDerivAt (altLog (d₁ m) (d₀ m) (d₁' m) (d₀' m)) (χ m x) x
  hint : ∀ m, IntegrableOn (χ m) (Ioi 0)
  h₁ : ∀ m, Tendsto (fun x => d₁ m x / x) (𝓝[>] 0) (𝓝 (c₁ m))
  h₀ : ∀ m, Tendsto (fun x => d₀ m x / x) (𝓝[>] 0) (𝓝 (c₀ m))
  h₁' : ∀ m, Tendsto (fun x => d₁' m x / x) (𝓝[>] 0) (𝓝 (c₁' m))
  h₀' : ∀ m, Tendsto (fun x => d₀' m x / x) (𝓝[>] 0) (𝓝 (c₀' m))
  hinf : ∀ m, Tendsto (altLog (d₁ m) (d₀ m) (d₁' m) (d₀' m)) atTop (𝓝 (ℓ m))
  hlim : Tendsto (fun m => (1 / 2) * (Real.log (c₁ m) - Real.log (c₀ m) - Real.log (c₁' m) +
    Real.log (c₀' m) - ℓ m) - scalarLogVolDD p Lcap m) atTop (𝓝 0)

namespace SchurBlockData

variable {p} {Lcap : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} (Z : SchurBlockData p Lcap χ)

/-- `−½ ∫₀^∞ χ_m = ½ (Σ± log cᵢ m − ℓ m)`. -/
theorem neg_half_integral (m : ℕ) :
    -(1 / 2) * ∫ x in Ioi 0, χ m x =
      (1 / 2) * (Real.log (Z.c₁ m) - Real.log (Z.c₀ m) - Real.log (Z.c₁' m) +
        Real.log (Z.c₀' m) - Z.ℓ m) :=
  neg_half_integral_altLogDet (Z.hc₁ m) (Z.hc₀ m) (Z.hc₁' m) (Z.hc₀' m) (Z.hderiv m)
    (Z.hint m) (Z.h₁ m) (Z.h₀ m) (Z.h₁' m) (Z.h₀' m) (Z.hinf m)

include Z in
/-- **`hzero` of the scalar pair residuals from the Schur-block data.** -/
theorem hzero : Tendsto (fun m => -(1 / 2) * (∫ lam in Ioi 0, χ m lam) -
    scalarLogVolDD p Lcap m) atTop (𝓝 0) :=
  Z.hlim.congr fun m => by rw [Z.neg_half_integral m]

end SchurBlockData

/-- **The scalar pair residuals with `hzero` supplied by Schur-block data** (R3e, part `C`). -/
def ScalarPairResiduals.ofSchur (D : ScalarCutData p)
    (hHSf₁ : ∀ m, ScalarForms.PoissonHS (D.F₁ m)) (hHSf₀ : ∀ m, ScalarForms.PoissonHS (D.F₀ m))
    (hHSc₁ : ∀ m, ScalarForms.PoissonHS (D.C₁ m)) (hHSc₀ : ∀ m, ScalarForms.PoissonHS (D.C₀ m))
    (hδ : ∀ m lam (hlam : 0 < lam)
      (T₁ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₁ m) lam hlam)
      (T₀ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₀ m) lam hlam)
      (T₁' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₁ m) lam hlam)
      (T₀' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₀ m) lam hlam),
      ∀ t, 0 < t → Archimedean.HeatZetaBridge.spectralTrace T₁.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₀.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₁'.m t +
        Archimedean.HeatZetaBridge.spectralTrace T₀'.m t = 0)
    (Ψ χ : ℕ → ℝ → ℝ) (hsplit : ∀ m, ∀ lam ∈ Ioi (0 : ℝ), D.Φ m lam = Ψ m lam + χ m lam)
    (hΨi : ∀ m, IntegrableOn (Ψ m) (Ioi 0)) (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Ψ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Ψ m lam) atTop (𝓝 0))
    (Z : SchurBlockData p D.Lcap χ) : ScalarPairResiduals p where
  toScalarCutData := D
  hHSf₁ := hHSf₁
  hHSf₀ := hHSf₀
  hHSc₁ := hHSc₁
  hHSc₀ := hHSc₀
  hδ := hδ
  Ψ := Ψ
  χ := χ
  hsplit := hsplit
  hΨi := hΨi
  hχi := Z.hint
  g := g
  hg := hg
  hbound := hbound
  hlim := hlim
  hzero := Z.hzero

end ArithCoh.Jorgenson.JoLu.ScalarSchurGate
