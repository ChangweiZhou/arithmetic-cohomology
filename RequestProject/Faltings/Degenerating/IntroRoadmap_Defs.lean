module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Introduction roadmap — definitions (§1)

Faltings, "Arakelov geometry on degenerating curves" (Crelle 771 (2021),
65–84), §1. The Faltings invariant `δ` at the boundary of the moduli space
of stable curves. Naive hope (FALSE): `δ` is a rational linear combination
of the `log |t_e|`. Actual answer: `δ` is a homogeneous-degree-one rational
function of the `log |t_e|` plus a log-log term. Green's functions: vertex
components get model + graph constant, annuli get linear interpolation +
corrections — all up to uniform `O(1)`. Method: graph model, then local
corrections plus one global constant. Deep claims are NAMED
(`PaperIntroClaims`); §§2–7 (siblings) prove them. No `sorry`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.IntroRoadmap

/-- §1 setup: semistable family over `S`; log-moduli, invariant, log-log term. -/
public structure DegenSetup where
  S : Type
  nE : ℕ
  logt : S → Fin nE → ℝ
  delta : S → ℝ
  loglogCorr : S → ℝ

/-- §1 "asymptotics": equality up to a uniformly bounded function. -/
public def AsymptoticEq {S : Type} (f g : S → ℝ) : Prop :=
  ∃ C : ℝ, ∀ s : S, |f s - g s| ≤ C

/-- The naive hope (FALSE per the paper): `δ` is a rational linear
combination of the `log |t_e|`, up to `O(1)`. -/
public def NaiveHope (setup : DegenSetup) : Prop :=
  ∃ q : Fin setup.nE → ℚ, ∃ C : ℝ, ∀ s : setup.S,
    |setup.delta s - ∑ e, (q e : ℝ) * setup.logt s e| ≤ C

/-- Shape of the answer: homogeneous-degree-one rational function in the
log-parameters (Theorem 7 gives the specific one). -/
public structure HomogDeg1RatFun (nE : ℕ) where
  toFun : (Fin nE → ℝ) → ℝ
  homog : ∀ (c : ℝ), 0 < c → ∀ u : Fin nE → ℝ, toFun (fun e => c * u e) = c * toFun u

/-- Actual behavior: homogeneous-degree-one rational function of the
`log |t_e|` plus log-log correction, up to `O(1)`. -/
public def ActualBehavior (setup : DegenSetup) (R : HomogDeg1RatFun setup.nE) : Prop :=
  ∃ C : ℝ, ∀ s : setup.S,
    |setup.delta s - (R.toFun (setup.logt s) + setup.loglogCorr s)| ≤ C

/-- Vertex data: `gc v` = graph-computable constant (§4), `G` actual,
`W` well-behaved model. -/
public structure GreenVertexData where
  nV : ℕ
  gc : Fin nV → ℝ
  G : Fin nV → ℝ
  W : Fin nV → ℝ

/-- On vertices: well-behaved function + graph constant, up to `O(1)`. -/
public def GreenVertexShape (D : GreenVertexData) : Prop :=
  ∃ C : ℝ, ∀ v : Fin D.nV, |D.G v - (D.W v + D.gc v)| ≤ C

/-- Annulus data: actual value, linear interpolation, explicit corrections. -/
public structure AnnulusData (nE : ℕ) where
  val : Fin nE → ℝ
  lerp : Fin nE → ℝ
  corr : Fin nE → ℝ

/-- On annuli: linear interpolation + corrections, up to `O(1)`. -/
public def GreenAnnulusShape {nE : ℕ} (A : AnnulusData nE) : Prop :=
  ∃ C : ℝ, ∀ e : Fin nE, |A.val e - (A.lerp e + A.corr e)| ≤ C

/-- The method: graph model `M` + local corrections `L` + one global constant, up to `O(1)`. -/
public def LinearModelShape {S : Type} (arFuns : List (S → ℝ)) : Prop :=
  ∃ M L : S → ℝ, ∃ c₀ : ℝ, ∀ F ∈ arFuns,
    AsymptoticEq F (fun s => M s + L s + c₀)

/-- Metrics: difference against a reference metric is uniformly bounded. -/
public def ReferenceMetricShape {S : Type} (metricDiff : S → ℝ) : Prop :=
  ∃ C : ℝ, ∀ s : S, |metricDiff s| ≤ C

/-- The paper's §1 claims as NAMED hypotheses (proved in §§2–7). -/
public structure PaperIntroClaims (setup : DegenSetup) where
  greenData : GreenVertexData
  annulusData : AnnulusData setup.nE
  arFuns : List (setup.S → ℝ)
  metricDiff : setup.S → ℝ
  main_result : ∃ R : HomogDeg1RatFun setup.nE, ActualBehavior setup R
  naive_refuted : ¬ NaiveHope setup
  green_vertex : GreenVertexShape greenData
  green_annulus : GreenAnnulusShape annulusData
  linear_model : LinearModelShape arFuns
  reference_metric : ReferenceMetricShape metricDiff

end ArithCoh.Faltings.Degenerating.IntroRoadmap
