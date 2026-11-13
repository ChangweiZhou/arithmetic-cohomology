import FaltingsTheorem4Families

/-! # Faltings 1984, Theorem 4(c),(d): H06 reduced to a smaller citation set (`‖θ‖`, Knudsen–Mumford)

Faltings, *Calculus on arithmetic surfaces*, pp. 396–402, 408–410. Roadmap Rev 8.4. The final
Theorem-4 rows of rr/FaltingsTheorem4Families.lean take the named input
`FaltingsThetaFamilyWeilHeight T` (`−χ/[K:ℚ]` is a Weil height for `Θ` on `P`), most of which is
Faltings' OWN argument (p. 409). Here the part that Faltings proves from Theorem 1 is formalized and
only classical facts (plus one residual Faltings input, see below) remain cited.

## (a) Ingredient 1 wired into `χ` (proved)
For an Arakelov divisor `D` with `H⁰(X_K, O(D)) = H¹(X_K, O(D)) = 0` (`OffTheta`, ranks of the actual
generic cohomology), place by place (`logMetric_offTheta`, `chi_offTheta`):
* finite part: the λ-lattice has norm `#H¹(X,O(D))_tors / #H⁰(X,O(D))_tors` (the determinant ideals
  of rank-zero modules are trivial: `hqDetIdeal_eq_one`, `lambdaLattice_absNorm_acyclic`);
* archimedean part at `w`: through the bridge `actualRRGreenLambdaNorm_gaga_scalar_base` (as packaged
  in `R08.frc_greenNorm_volumeElement`, citation `FaltingsGagaCanonicalBase`) the metric of the generic
  volume element is the Theorem-1 norm `ν(D_w)` of the `ν0`-normalized system; `χ_geom = 0`; Theorem-1
  uniqueness gives `ν = κ_w · ν_norm`; ingredient 1 (`xSigma_theorem1_theta_offTheta`) gives
  `ν_norm(D_w)·‖θ‖_w(D_w) = exp(−δ_w/8)`. Hence
  `χ(D) = −(log #H¹ − log #H⁰_tors) − Σ_w ε_w log(κ_w · exp(−δ_w/8) / ‖θ‖_w(D_w))`.
* `‖θ‖_w` on `Pic^{g−1}(X_w) ∖ Θ` is DEFINED (`thetaNormAt`) as `‖θ‖(ΣP − Q)` at a general divisor
  linearly equivalent to `D_w`; independence of the choice is `xSigma_thetaNorm_linEquiv_invariant`.

## (b) The concrete theta height and the reduction of H06
`thetaHeight D = (log #H¹(X,O(D))_tors − log #H⁰(X,O(D))_tors − Σ_w ε_w log ‖θ‖_w(D_w)) / [K:ℚ]`
(finite part: Knudsen–Mumford's local lengths of the determinant of cohomology, i.e. the finite
intersection of `s_D` with the closure of `Θ` up to fibral components; archimedean part: `‖θ‖`).
**Proved** (`faltingsModuliChi_offTheta`, at `A = μ_Ar`): `χ(E) = c − [K:ℚ]·thetaHeight(E)` EXACTLY for
every `E` off `Θ`, with one constant `c = Σ_w ε_w(δ_w/8 − log κ_w)` (H06 off `Θ`).
`thetaFamilyWeilHeight_of_citations` then derives `FaltingsThetaFamilyWeilHeight T` from:
* **`FaltingsThetaConcreteWeil`** (classical): off `Θ`, `thetaHeight` and `T.thetaHeight` differ by
  `O(1)` on `P` — Knudsen–Mumford (1976) (divisor of the canonical section of `λ^{−1}` on `P` is `Θ̄`
  plus fibral components, `(s_E·Θ̄)_v = length H¹ − length H⁰_tors`), and continuity of `‖θ‖` on the
  Jacobian (`θ` holomorphic, `−log‖θ‖` a Weil function for `Θ`), Weil's height machine;
* **`FaltingsThetaOnTheta`** (Faltings' own, residual ingredient 3): the bounded comparison at the
  points of `P` ON `Θ` (`H⁰(X_K, O(E)) ≠ 0`). Not reducible in the tree: it is the continuity of the
  Theorem-1 metric on `λ` over `Pic^{g−1}(X_w)` across `Θ` (pp. 396–397), and the tree has no line
  bundle over the Jacobian. It cannot be avoided by restricting to off-`Θ` points: `Pic^{g−1}(K)` can
  lie entirely in `Θ` (e.g. bielliptic genus 3 with `Pic²(K) ⊂ π^*Pic¹(E)`) while `D` is non-torsion.

## Final theorems (Theorem 4(c), radical, last assertion, H11, 4(d))
`faltingsHodge_theorem4c_theta`, `faltingsHodge_perp_square_zero_iff_theta`,
`faltingsHodge_index_nonpos_theta`, `faltingsHodge_numTrivial_torsion_theta`,
`faltingsHodge_theorem4d_theta`. Hypotheses: the paper's; genus `≥ 1` at every place (`hgX`) and
`ConnectedSpace X_w`; `A = μ_Ar` (`hA`); citations: `Γb` (GAGA), per place Jacobi inversion, Abel,
pair generation; `T` with H05, H07 (Néron–Tate), H12 (4(d)); `FaltingsThetaConcreteWeil`;
`FaltingsThetaOnTheta`. `FaltingsThetaFamilyWeilHeight` is no longer a hypothesis.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.SerreLambda ArithCoh.DRR
open ArithCoh.SheafCoh ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.Lambda.RGamma ArithCoh.Faltings.Theorem2
open scoped Classical BigOperators TensorProduct

local macro "t4Coord%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.Theta4

theorem detIdeal_of_isEmpty {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Module R V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (b : Module.Basis ι K V) (Λ : Submodule R V) : detIdeal b Λ = 1 := by
  unfold detIdeal
  have h : Set.range (fun v : ι → Λ => b.det (fun i => (v i : V))) = {1} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, Module.Basis.det_apply, Matrix.det_isEmpty]
    exact ⟨fun ⟨_, hv⟩ => hv.symm, fun hx => ⟨isEmptyElim, hx.symm⟩⟩
  rw [h, ← Submodule.one_eq_span]

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

theorem hqDetIdeal_eq_one (q : ℕ) (hq : originalHRRank C L q = 0) :
    hqDetIdeal C L hL q = 1 := by
  haveI := (t4Coord% originalHRFinite) C L hL q
  haveI : IsEmpty (Fin (originalHRRank C L q)) := by rw [hq]; infer_instance
  apply Units.ext
  rw [hqDetIdeal, (IntegralDeterminantData.ofBasis (𝓞 K) K (HR (baseHom C.f) L q)
    ((t4Coord% originalHRBasis) C L hL q)).lattice_eq, Units.val_one]
  haveI : IsEmpty (Fin (IntegralDeterminantData.ofBasis (𝓞 K) K (HR (baseHom C.f) L q)
      ((t4Coord% originalHRBasis) C L hL q)).rank) := by
    change IsEmpty (Fin (originalHRRank C L q)); infer_instance
  exact detIdeal_of_isEmpty _ _

/-- With `H⁰(X_K, L) = H¹(X_K, L) = 0` the λ-lattice has norm `#H¹(X, L) / #H⁰(X, L)_tors`. -/
theorem lambdaLattice_absNorm_acyclic (h0 : originalHRRank C L 0 = 0)
    (h1 : originalHRRank C L 1 = 0) :
    (FractionalIdeal.absNorm (lambdaLattice C L hL) : ℝ) =
      (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)) : ℝ) *
        (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) : ℝ)⁻¹ := by
  rw [lambdaLattice_absNorm, hqDetIdeal_eq_one C L hL 0 h0, hqDetIdeal_eq_one C L hL 1 h1,
    ActualBoundaryFlag.latticeNorm_one, inv_one, one_mul, one_mul]

end Surface


theorem volAbs_of_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (h : finrank ℂ V = 0) {n : ℕ} (hn : n = 0) (v : Fin n → V) : volAbs v = 1 := by
  subst hn; exact volAbs_zero h v

local instance theta4FibreTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

section Fibre

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "θN" p₀ => xSigmaThetaNormPic C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected
  (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀)
local notation "δAr" p₀ => FaltingsDeltaSpec.delta
  (faltingsDeltaSpecXSigma_riemann C σ hSmooth P hGI hg hConnected p₀)

/-- `ΣP − Q` (`P = Pt`) is a general divisor linearly equivalent to `E` (`E − div f = ΣP − Q`). -/
def ThetaRep (p₀ : ComplexRationalPoint C₀ σ) (E : ComplexFibreAnalyticDivisor C₀ σ)
    (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q : ComplexRationalPoint C₀ σ) : Prop :=
  ∃ N : ComplexFibreAnalyticDivisor C₀ σ, Nonempty (XSigmaUnit C₀ σ hSmooth N) ∧
    FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q ∧
    E - N = ∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1

/-- **`‖θ‖` on `Pic^{g−1}(X_σ) ∖ Θ`**: the value `‖θ‖(ΣP − Q)` at a general divisor linearly
equivalent to `E` (well defined by `xSigma_thetaNorm_linEquiv_invariant`); `1` if there is none. -/
def thetaNormAt (p₀ : ComplexRationalPoint C₀ σ) (E : ComplexFibreAnalyticDivisor C₀ σ) : ℝ :=
  if h : ∃ PtQ : (Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) × ComplexRationalPoint C₀ σ,
      ThetaRep C σ hSmooth P hGI hg hConnected p₀ E PtQ.1 PtQ.2
  then (θN p₀) h.choose.1 h.choose.2 else 1

/-- **Ingredient 1 for the descended `‖θ‖`**: `ν(E) · ‖θ‖(E) = exp(−δ/8)` for every `E` with
`L(E) = Ω(E) = 0`, every normalized Theorem-1 system `ν`. -/
theorem nu_mul_thetaNormAt (p₀ : ComplexRationalPoint C₀ σ)
    (hrep : XSigmaJacobiRepresentationDiv C σ hSmooth P hGI hg hConnected p₀)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    (hpair : XSigmaPrincipalPairGenerated C σ hSmooth P hGI hg hConnected p₀)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (E : ComplexFibreAnalyticDivisor C₀ σ)
    (hL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0)
    (hΩ : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0) :
    ν E * thetaNormAt C σ hSmooth P hGI hg hConnected p₀ E = Real.exp (-(δAr p₀) / 8) := by
  obtain ⟨N, u, Pt, Q, hgen, hE, heq⟩ :=
    xSigma_theorem1_theta_offTheta C σ hSmooth P hGI hg hConnected p₀ hrep hAbel hpair hν hnorm
      E hL hΩ
  have hex : ∃ PtQ : (Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) × ComplexRationalPoint C₀ σ,
      ThetaRep C σ hSmooth P hGI hg hConnected p₀ E PtQ.1 PtQ.2 := ⟨(Pt, Q), N, ⟨u⟩, hgen, hE⟩
  unfold thetaNormAt
  rw [dif_pos hex]
  obtain ⟨N', ⟨u'⟩, hgen', hE'⟩ := hex.choose_spec
  rw [← xSigma_thetaNorm_linEquiv_invariant C σ hSmooth P hGI hg hConnected p₀ hAbel hpair E hL hΩ
    u u' Pt _ Q _ hgen hgen' hE hE']
  exact heq

end Fibre

local macro "t4Dens%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

section Global

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth)
  [∀ w : InfinitePlace K,
    ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "μAr" => fun (w : InfinitePlace K) => arakelovMuAr C (InfinitePlace.embedding w)
  hSmooth hGI (hg w)
local notation "hCon" w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth hGI
local notation "LD" D' => RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim D'
local notation "EAt" D' "," w => actualRRDivisorAtPlace C.toProjectiveFlatRelativeCurve hregular hdim
  (InfinitePlace.embedding w) D'

/-- **`O(D)` lies off `Θ` generically**: `H⁰(X_K, O(D)) = H¹(X_K, O(D)) = 0` (ranks of the actual
generic cohomology `K ⊗ H^q(X, O(D))`). -/
def OffTheta (D : RR.Divisor C₀) : Prop :=
  originalHRRank C₀ (LD D) 0 = 0 ∧ originalHRRank C₀ (LD D) 1 = 0

/-- **The finite part of the theta height** (the Knudsen–Mumford quantity of the determinant of
cohomology): `log #H¹(X, O(D))_tors − log #H⁰(X, O(D))_tors`. -/
def finiteThetaPart (D : RR.Divisor C₀) : ℝ :=
  Real.log (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.toProjectiveFlatRelativeCurve.f) (LD D) 1)) : ℝ) -
    Real.log (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.toProjectiveFlatRelativeCurve.f) (LD D) 0)) : ℝ)

/-- `δ(X_w)` (D04 at `μ_Ar`, base point `p₀ w`). -/
def deltaAt (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (w : InfinitePlace K) : ℝ :=
  FaltingsDeltaSpec.delta (faltingsDeltaSpecXSigma_riemann C w.embedding hSmooth (P w) hGI (hg w)
    (hCon w) (p₀ w))

/-- `‖θ‖_w(D ⊗_w ℂ)` (`thetaNormAt` at the place `w`). -/
def thetaNormPlace (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (D : RR.Divisor C₀) (w : InfinitePlace K) : ℝ :=
  thetaNormAt C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w) (EAt D, w)

/-- **The concrete theta height** of `O(D)`:
`h_Θ(D) = (log #H¹(X,O(D))_tors − log #H⁰(X,O(D))_tors − Σ_w ε_w log ‖θ‖_w(D_w)) / [K:ℚ]`. -/
def thetaHeight (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (D : RR.Divisor C₀) : ℝ :=
  (finiteThetaPart C hregular hdim D -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (thetaNormPlace C hregular hdim hSmooth P hGI hg p₀ D w)) /
    (Module.finrank ℚ K : ℝ)

/-- The normalized Theorem-1 system at `w` (Faltings p. 401). -/
def nuNorm (w : InfinitePlace K) : ComplexFibreAnalyticDivisor C₀ w.embedding → ℝ :=
  (xSigma_exists_normalized_system C w.embedding hSmooth (P w) hGI (hg w) (hCon w)).choose

/-- The ratio `κ_w` of the `ν0`-normalized Theorem-1 system to the normalized one. -/
def kappaAt (ν0 : ∀ w : InfinitePlace K,
      pointLambda C.toProjectiveFlatRelativeCurve w.embedding (complexLine C.toProjectiveFlatRelativeCurve
        w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (Γb : R08.FrcGagaCitation C hregular hdim hSmooth P (μAr) hGI) (w : InfinitePlace K) : ℝ :=
  R08.frcNu Γb ν0 hν0Pos hg w 0 / nuNorm C hSmooth P hGI hg w 0

/-- **Ingredient 1 at one place, through GAGA**: for `O(D)` off `Θ` generically, the Theorem-1
metric of the generic volume element of `λ(RΓ(X, O(D)))` at `w` is `κ_w · exp(−δ_w/8) / ‖θ‖_w(D_w)`,
in logarithms `log κ_w − δ_w/8 − log ‖θ‖_w(D_w)` (and `‖θ‖_w(D_w) > 0`). -/
theorem logMetric_offTheta (ν0 : ∀ w : InfinitePlace K,
      pointLambda C.toProjectiveFlatRelativeCurve w.embedding (complexLine C.toProjectiveFlatRelativeCurve
        w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x) (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (Γb : R08.FrcGagaCitation C hregular hdim hSmooth P (μAr) hGI)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K,
      XSigmaJacobiRepresentationDiv C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal C w.embedding hSmooth (P w) (hg w) (hCon w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K,
      XSigmaPrincipalPairGenerated C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w))
    (D : RR.Divisor C₀) (hD : OffTheta C hregular hdim D) (w : InfinitePlace K) :
    0 < thetaNormPlace C hregular hdim hSmooth P hGI hg p₀ D w ∧
    Real.log (actualRRGreenLambdaNorm C₀ hregular hdim hSmooth P (μAr) (fun w => hCon w) ν0 hν0Hom
        hν0Pos D w ((t4Dens% originalPointVolumeElement) C₀ (LD D)
          (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D) w.embedding)) =
      Real.log (kappaAt C hregular hdim hSmooth P hGI hg ν0 hν0Pos Γb w) - deltaAt C hSmooth P hGI hg p₀ w / 8 -
        Real.log (thetaNormPlace C hregular hdim hSmooth P hGI hg p₀ D w) := by
  obtain ⟨h0, h1⟩ := hD
  have hfinL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ w.embedding hSmooth (EAt D, w)) = 0 :=
    (R08.frcGaga Γb D w).e0.finrank_eq.symm.trans
      ((finrank_eq_card_basis ((t4Dens% originalHRPointBasis) C₀ (LD D)
        (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D) w.embedding 0)).trans
        ((Fintype.card_fin _).trans h0))
  have hfinΩ : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ w.embedding hSmooth (EAt D, w)) = 0 :=
    (R08.frc_finrank_omega Γb D w).trans h1
  have hvol := R08.frc_greenNorm_volumeElement Γb ν0 hν0Hom hν0Pos D w
    (R08.frcNu_isSystem Γb ν0 hν0Pos hg w) (R08.frcNu_zero Γb ν0 hν0Pos hg w) h1
  have hva : volAbs ⇑(R08.frcGagaBasis Γb D w) = 1 := volAbs_of_zero hfinL h0 _
  have hχ : actualRRGeometricEuler C₀ hregular hdim D = 0 := by
    unfold actualRRGeometricEuler
    change ((originalHRRank C₀ (LD D) 0 : ℕ) : ℝ) - ((originalHRRank C₀ (LD D) 1 : ℕ) : ℝ) = 0
    rw [h0, h1]; simp
  rw [hva, hχ, mul_zero, Real.exp_zero, one_mul, one_mul] at hvol
  obtain ⟨hνn, hnorm⟩ :=
    (xSigma_exists_normalized_system C w.embedding hSmooth (P w) hGI (hg w) (hCon w)).choose_spec
  obtain ⟨c, hc, hcD⟩ := xSigmaArakelov_system_unique C w.embedding hSmooth (P w) hGI (hg w) (hCon w)
    hνn (R08.frcNu_isSystem Γb ν0 hν0Pos hg w)
  have hθ := nu_mul_thetaNormAt C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w) (hrep w)
    (hAbel w) (hpair w) hνn hnorm (EAt D, w) hfinL hfinΩ
  have hpos0 : 0 < nuNorm C hSmooth P hGI hg w 0 := hνn.pos 0
  have hposE : 0 < nuNorm C hSmooth P hGI hg w (EAt D, w) := hνn.pos _
  have hκ : kappaAt C hregular hdim hSmooth P hGI hg ν0 hν0Pos Γb w = c := by
    unfold kappaAt
    rw [hcD 0]
    field_simp
    rfl
  have hθpos : 0 < thetaNormPlace C hregular hdim hSmooth P hGI hg p₀ D w := by
    unfold thetaNormPlace
    by_contra hle
    push_neg at hle
    have : nuNorm C hSmooth P hGI hg w (EAt D, w) *
        thetaNormAt C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w) (EAt D, w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hposE.le hle
    have he := Real.exp_pos (-(FaltingsDeltaSpec.delta (faltingsDeltaSpecXSigma_riemann C
      w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w))) / 8)
    change nuNorm C hSmooth P hGI hg w (EAt D, w) * _ = _ at hθ
    linarith
  refine ⟨hθpos, ?_⟩
  change Real.log (actualRRGreenLambdaNorm C₀ hregular hdim hSmooth P (μAr) (fun w => hCon w) ν0
    hν0Hom hν0Pos D w ((t4Dens% originalPointVolumeElement) C₀ (LD D)
      (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D) w.embedding)) = _
  rw [hvol, hcD, hκ]
  change Real.log (c * nuNorm C hSmooth P hGI hg w (EAt D, w)) = _
  have hE : nuNorm C hSmooth P hGI hg w (EAt D, w) =
      Real.exp (-deltaAt C hSmooth P hGI hg p₀ w / 8) /
        thetaNormPlace C hregular hdim hSmooth P hGI hg p₀ D w := by
    rw [eq_div_iff hθpos.ne']
    exact hθ
  rw [hE, Real.log_mul hc.ne' (div_pos (Real.exp_pos _) hθpos).ne',
    Real.log_div (Real.exp_pos _).ne' hθpos.ne', Real.log_exp]
  ring

/-- The constant `c = Σ_w ε_w (δ_w/8 − log κ_w)` of the off-`Θ` formula. -/
def chiConst (ν0 : ∀ w : InfinitePlace K,
      pointLambda C.toProjectiveFlatRelativeCurve w.embedding (complexLine C.toProjectiveFlatRelativeCurve
        w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (Γb : R08.FrcGagaCitation C hregular hdim hSmooth P (μAr) hGI)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) * (deltaAt C hSmooth P hGI hg p₀ w / 8 -
    Real.log (kappaAt C hregular hdim hSmooth P hGI hg ν0 hν0Pos Γb w))

/-- **H06 off `Θ`, proved (ingredient 1 wired into `χ`).** For an Arakelov divisor `D` with
`H⁰(X_K, O(D)) = H¹(X_K, O(D)) = 0`, place by place:
`χ(D) = −(log #H¹(X,O(D)) − log #H⁰(X,O(D))_tors) − Σ_w ε_w (log κ_w − δ_w/8 − log ‖θ‖_w(D_w))`,
i.e. `χ(D) = c − [K:ℚ]·h_Θ(D)` for the concrete theta height `thetaHeight`. Inputs: the GAGA
citation `Γb` and, per place, Jacobi inversion, Abel, pair generation. -/
theorem chi_offTheta (ν0 : ∀ w : InfinitePlace K,
      pointLambda C.toProjectiveFlatRelativeCurve w.embedding (complexLine C.toProjectiveFlatRelativeCurve
        w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x) (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (Γb : R08.FrcGagaCitation C hregular hdim hSmooth P (μAr) hGI)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K,
      XSigmaJacobiRepresentationDiv C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal C w.embedding hSmooth (P w) (hg w) (hCon w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K,
      XSigmaPrincipalPairGenerated C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w))
    (D : RR.Divisor C₀) (hD : OffTheta C hregular hdim D) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P (μAr) (fun w => hCon w) ν0 hν0Hom hν0Pos D =
      chiConst C hregular hdim hSmooth P hGI hg ν0 hν0Pos Γb p₀ -
        (Module.finrank ℚ K : ℝ) * thetaHeight C hregular hdim hSmooth P hGI hg p₀ D := by
  have hdeg := actualRRGreenLambdaLine_degree C₀ hregular hdim hSmooth P (μAr) (fun w => hCon w)
    ν0 hν0Hom hν0Pos D
  rw [← hdeg]
  unfold ArithCoh.Parshin.MetrizedFractionalLine.degree
  change -Real.log (FractionalIdeal.absNorm (lambdaLattice C₀ (LD D)
      (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D)) : ℝ) -
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (actualRRGreenLambdaNorm C₀ hregular hdim
      hSmooth P (μAr) (fun w => hCon w) ν0 hν0Hom hν0Pos D w
        ((t4Dens% originalPointVolumeElement) C₀ (LD D)
          (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D) w.embedding)) = _
  rw [lambdaLattice_absNorm_acyclic C₀ (LD D) (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D)
    hD.1 hD.2]
  haveI := hqTorsion_finite C₀ (LD D) (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D) 1
  haveI := hqTorsion_finite C₀ (LD D) (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D) 0
  have h1pos : (0 : ℝ) < Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.toProjectiveFlatRelativeCurve.f) (LD D) 1)) := by
    exact_mod_cast Nat.card_pos
  have h0pos : (0 : ℝ) < Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.toProjectiveFlatRelativeCurve.f) (LD D) 0)) := by
    exact_mod_cast Nat.card_pos
  rw [Real.log_mul h1pos.ne' (inv_ne_zero h0pos.ne'), Real.log_inv]
  rw [Finset.sum_congr rfl fun w _ => by
    rw [(logMetric_offTheta C hregular hdim hSmooth P hGI hg ν0 hν0Hom hν0Pos Γb p₀ hrep hAbel
      hpair D hD w).2]]
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))).ne'
  unfold chiConst thetaHeight finiteThetaPart
  rw [mul_div_cancel₀ _ hd]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end Global

/-! ### The moduli surface: the off-`Θ` formula for `faltingsModuliChi` and the citations -/

section Moduli

open ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
  (hgX : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
  [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)]

local notation "μArX" => fun (w : InfinitePlace K) => arakelovMuAr X.C (InfinitePlace.embedding w)
  X.smooth X.geomIrred (hgX w)
local notation "hConX" w => complexRationalPoint_preconnected X.C₀ (InfinitePlace.embedding w)
  X.smooth X.geomIrred

set_option maxHeartbeats 2000000 in
/-- **H06 off `Θ` on the moduli surface** (`A = μ_Ar`): with `c = chiConst`,
`χ(E) = c − [K:ℚ]·h_Θ(E)` for every `E` with `H⁰(X_K, O(E)) = H¹(X_K, O(E)) = 0`. -/
theorem faltingsModuliChi_offTheta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (E : RR.Divisor X.C₀) (hE : OffTheta X.C X.regular X.dim E) :
    faltingsModuliChi N X E =
      chiConst (C := X.C) (hregular := X.regular) (hdim := X.dim) (hSmooth := X.smooth)
          (P := N.P K X) (hGI := X.geomIrred) (hg := hgX) (ν0 := N.ν0 K X)
          (hν0Pos := N.ν0_pos K X) (Γb := Γb) (p₀ := p₀) -
        (Module.finrank ℚ K : ℝ) *
          thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀ E := by
  unfold faltingsModuliChi
  rw [hA]
  exact chi_offTheta X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX (N.ν0 K X)
    (N.ν0_hom K X) (N.ν0_pos K X) Γb p₀ hrep hAbel hpair E hE

/-- **Classical citation (Knudsen–Mumford + Weil functions)**: off `Θ`, the concrete theta height
`h` (finite part `log #H¹ − log #H⁰_tors`, archimedean part `−Σ ε_w log ‖θ‖_w`) differs from the
theta height of `T` by a bounded amount on `P`. -/
def FaltingsThetaConcreteWeil (T : FaltingsHodgeThetaData N X) (h : RR.Divisor X.C₀ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ E : RR.Divisor X.C₀, faltingsHodgeDeg X E = (g : ℝ) - 1 → T.InP E →
    OffTheta X.C X.regular X.dim E → |h E - T.thetaHeight (T.pt E)| ≤ B

/-- **Faltings' own residual input (ingredient 3)**: at the points of `P` ON `Θ`
(`H⁰(X_K, O(E)) ≠ 0` or `H¹ ≠ 0`), `χ(E) = c − [K:ℚ]·h_Θ(E) + O(1)`. -/
def FaltingsThetaOnTheta (T : FaltingsHodgeThetaData N X) : Prop :=
  ∃ c B : ℝ, ∀ E : RR.Divisor X.C₀, faltingsHodgeDeg X E = (g : ℝ) - 1 → T.InP E →
    ¬ OffTheta X.C X.regular X.dim E →
    |faltingsModuliChi N X E - (c - (Module.finrank ℚ K : ℝ) * T.thetaHeight (T.pt E))| ≤ B

omit [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)] in
/-- The bounded family citation from an exact off-`Θ` formula, the Weil comparison and the
on-`Θ` input. -/
theorem thetaFamilyWeilHeight_of_offTheta (T : FaltingsHodgeThetaData N X)
    (h : RR.Divisor X.C₀ → ℝ) (c₁ : ℝ)
    (hoff : ∀ E : RR.Divisor X.C₀, OffTheta X.C X.regular X.dim E →
      faltingsModuliChi N X E = c₁ - (Module.finrank ℚ K : ℝ) * h E)
    (hKM : FaltingsThetaConcreteWeil N X T h) (hOn : FaltingsThetaOnTheta N X T) :
    FaltingsThetaFamilyWeilHeight T := by
  obtain ⟨B₁, hB₁⟩ := hKM
  obtain ⟨c₂, B₂, hB₂⟩ := hOn
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  refine ⟨c₁, d * |B₁| + |B₂| + |c₁ - c₂|, fun E hE hP => ?_⟩
  by_cases hO : OffTheta X.C X.regular X.dim E
  · rw [hoff E hO]
    have h1 := hB₁ E hE hP hO
    have heq : c₁ - d * h E - (c₁ - d * T.thetaHeight (T.pt E)) =
        -(d * (h E - T.thetaHeight (T.pt E))) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hd]
    have : d * |h E - T.thetaHeight (T.pt E)| ≤ d * |B₁| :=
      mul_le_mul_of_nonneg_left (h1.trans (le_abs_self B₁)) hd.le
    linarith [abs_nonneg B₂, abs_nonneg (c₁ - c₂)]
  · have h2 := hB₂ E hE hP hO
    have heq : faltingsModuliChi N X E - (c₁ - d * T.thetaHeight (T.pt E)) =
        (faltingsModuliChi N X E - (c₂ - d * T.thetaHeight (T.pt E))) + (c₂ - c₁) := by ring
    rw [heq]
    have h3 := abs_add_le (faltingsModuliChi N X E - (c₂ - d * T.thetaHeight (T.pt E))) (c₂ - c₁)
    rw [abs_sub_comm c₂ c₁] at h3
    have : 0 ≤ d * |B₁| := mul_nonneg hd.le (abs_nonneg _)
    linarith [le_abs_self B₂]

/-- **H06 (bounded form) from the reduced citation set**: the proved off-`Θ` formula
(`faltingsModuliChi_offTheta`), the classical Weil comparison `FaltingsThetaConcreteWeil` and the
on-`Θ` input `FaltingsThetaOnTheta` give `FaltingsThetaFamilyWeilHeight T`. -/
theorem thetaFamilyWeilHeight_of_citations (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hOn : FaltingsThetaOnTheta N X T) :
    FaltingsThetaFamilyWeilHeight T :=
  thetaFamilyWeilHeight_of_offTheta N X T _ _
    (fun E hE => faltingsModuliChi_offTheta N X hgX hA Γb p₀ hrep hAbel hpair E hE) hKM hOn

/-- **Faltings 1984, Theorem 4(c)** (p. 408–409), reduced citations: for `D ⟂ V_v` (all `v`),
`deg D = 0`: `(D, D) = −2[K:ℚ]·ĥ(O(D))`. -/
theorem faltingsHodge_theorem4c_theta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hOn : FaltingsThetaOnTheta N X T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D =
      -2 * (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X D) :=
  faltingsHodge_theorem4c_families N X T h05 (thetaFamilyWeilHeight_of_citations N X hgX hA Γb p₀ hrep hAbel hpair T hKM hOn) h07 D hD hdeg

/-- Theorem 4(c), radical: for `D ⟂ V`, `(D, D) = 0` iff `O(D)` is torsion. -/
theorem faltingsHodge_perp_square_zero_iff_theta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hOn : FaltingsThetaOnTheta N X T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D = 0 ↔ IsOfFinAddOrder (faltingsHodgeCls N X D) :=
  faltingsHodge_perp_square_zero_iff_families N X T h05 (thetaFamilyWeilHeight_of_citations N X hgX hA Γb p₀ hrep hAbel hpair T hKM hOn) h07 D hD hdeg

/-- **Theorem 4, last assertion** (p. 408): `deg D = 0 ⇒ (D, D) ≤ 0`. -/
theorem faltingsHodge_index_nonpos_theta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hOn : FaltingsThetaOnTheta N X T) :
    FaltingsHodgeIndexNonpos N X :=
  faltingsHodge_index_nonpos_families N X T h05 (thetaFamilyWeilHeight_of_citations N X hgX hA Γb p₀ hrep hAbel hpair T hKM hOn) h07

/-- **H11**: a numerically trivial divisor has torsion class. -/
theorem faltingsHodge_numTrivial_torsion_theta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hOn : FaltingsThetaOnTheta N X T) (D : RR.Divisor X.C₀)
    (h : ∀ y, (faltingsModuliPairing N X).pair D y = 0) :
    IsOfFinAddOrder (faltingsHodgeCls N X D) :=
  faltingsHodge_numTrivial_torsion_families N X T h05 (thetaFamilyWeilHeight_of_citations N X hgX hA Γb p₀ hrep hAbel hpair T hKM hOn) h07 D h

/-- **Faltings 1984, Theorem 4(d)** (p. 408): signature, reduced citations (+ H12). -/
theorem faltingsHodge_theorem4d_theta (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g) (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hOn : FaltingsThetaOnTheta N X T)
    (h12 : FaltingsHodgeMordellWeil N X) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ S, ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = v.asIdeal →
        (X.C₀.f q.1).asIdeal = v.asIdeal → p = q) ∧
      ((∃ h : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair h h) ∧
        ∀ x y : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair x x →
          (faltingsModuliPairing N X).pair x x * (faltingsModuliPairing N X).pair y y ≤
            (faltingsModuliPairing N X).pair x y ^ 2) ∧
      (∃ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S) → RR.Divisor X.C₀,
        FaltingsHodgeNegDef (faltingsModuliPairing N X) e) ∧
      ∀ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S + 1) →
          RR.Divisor X.C₀,
        ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e :=
  faltingsHodge_theorem4d_families N X hg hgen T h05 (thetaFamilyWeilHeight_of_citations N X hgX hA Γb p₀ hrep hAbel hpair T hKM hOn) h07 h12

end Moduli

end ArithCoh.Faltings.Theta4

#print axioms ArithCoh.Faltings.Theta4.detIdeal_of_isEmpty
#print axioms ArithCoh.Faltings.Theta4.hqDetIdeal_eq_one
#print axioms ArithCoh.Faltings.Theta4.lambdaLattice_absNorm_acyclic
#print axioms ArithCoh.Faltings.Theta4.nu_mul_thetaNormAt
#print axioms ArithCoh.Faltings.Theta4.logMetric_offTheta
#print axioms ArithCoh.Faltings.Theta4.chi_offTheta
#print axioms ArithCoh.Faltings.Theta4.faltingsModuliChi_offTheta
#print axioms ArithCoh.Faltings.Theta4.thetaFamilyWeilHeight_of_offTheta
#print axioms ArithCoh.Faltings.Theta4.thetaFamilyWeilHeight_of_citations
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_theorem4c_theta
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_perp_square_zero_iff_theta
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_index_nonpos_theta
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_numTrivial_torsion_theta
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_theorem4d_theta
