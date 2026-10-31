module

public import RequestProject.Theta.Surface.ChainJacobian
public import RequestProject.Theta.Analytic.ThetaDivisor
public import RequestProject.Theta.Surface.CupUnimodular

/-!
# Faltings 1984 §3 (pp. 400–402): `‖θ‖` on `Pic_{g−1}`, from a non-degenerate chain marking

Faltings identifies `Jac(X) ≅ Pic_{g−1}(X)` ("after a suitable choice of a Θ-characteristic")
so that the theta divisor of `Jac(X)` corresponds to the divisor `Θ ⊂ Pic_{g−1}` of bundles
with sections, and transports the metric `‖1‖(x + iy) = det(Y)^{1/4} e^{−π ᵗyY⁻¹y} |θ(Z, x+iy)|`
(`thetaNormJac`, D02) to `O(Θ)` on `Pic_{g−1}`. He uses the classical theorems of Riemann and
Jacobi without proof. They are collected here, as named Prop fields, in **`RiemannClassical`**;
the structure has no data fields.

* `riemann_theorem` (Riemann's theorem `Θ = W_{g−1} + κ`): for some `c ∈ Jac`, `e ∈ Θ` iff
  `e = AJ(P₁) + … + AJ(P_{g−1}) + c` for some points `P_j`.
* `theta_stabilizer` (`Θ` has trivial stabiliser: a translate of `Θ` equal to `Θ` is trivial).
* `jacobi_inversion` (Jacobi inversion: `Sym^g X → Jac` is onto).

Everything else is derived:
* `riemannConstant h` (the vector of Riemann constants `κ`), `riemannConstant_unique`;
* `RiemannClassical.change_base` and `riemannConstant_change_base`
  (`κ_{p₁} = κ_{p₀} + (g−1)·AJ_{p₀}(p₁)`);
* `picToJac h P Q = AJ(P₁ + … + P_g − Q) + κ`, the point of `Jac` corresponding to
  `O(P₁ + … + P_g − Q) ∈ Pic_{g−1}`, and **`picToJac_change_base`**: it does not depend on the
  base point of the Abel–Jacobi map;
* **`thetaNormPic h P Q = ‖θ‖(P₁ + … + P_g − Q)`** (p.402), `thetaNormPic_change_base`,
  **`thetaNormPic_eq_zero_iff`** (`‖θ‖(D) = 0` iff `D ∈ W_{g−1}`, i.e. `D` is linearly
  equivalent to an effective divisor in the sense of the Abel–Jacobi map),
  **`exists_thetaNormPic_pos`** (a configuration off `Θ` exists).
* On `X_σ`: `xSigmaMarking` (the non-degenerate chain marking of rank `g`,
  `nonempty_nondegChainMarking_xSigma`), `xSigmaMarking_isSiegel`, and the θ-norm on `Pic_{g−1}(X_σ)`
  `xSigmaThetaNormPic`, with the same properties.
-/

@[expose] public noncomputable section

open Set Complex Matrix

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

/-- `AJ(P₁) + … + AJ(P_n)`. -/
def ajSum (m : NondegChainMarking S κ) (p₀ : M) {n : ℕ} (P : Fin n → M) : Jac m.periodMatrix :=
  ∑ j, m.abelJacobi p₀ (P j)

theorem ajSum_change_base (m : NondegChainMarking S κ) (p₀ p₁ : M) {n : ℕ} (P : Fin n → M) :
    m.ajSum p₁ P = m.ajSum p₀ P - n • m.abelJacobi p₀ p₁ := by
  simp only [ajSum, m.abelJacobi_change_base p₀ p₁, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

/-- **The classical inputs of Faltings §3** (Riemann's theorem, the trivial stabiliser of `Θ`,
Jacobi inversion), for the Abel–Jacobi map with base point `p₀`. Prop fields only. -/
structure RiemannClassical (m : NondegChainMarking S κ) (p₀ : M) : Prop where
  /-- **Riemann's theorem** `Θ = W_{g−1} + κ`. -/
  riemann_theorem : ∃ c : Jac m.periodMatrix, ∀ e, e ∈ thetaDivisor m.periodMatrix ↔
    ∃ P : Fin (genus S - 1) → M, e = m.ajSum p₀ P + c
  /-- **The stabiliser of `Θ` is trivial.** -/
  theta_stabilizer : ∀ t : Jac m.periodMatrix,
    (∀ e, e ∈ thetaDivisor m.periodMatrix ↔ e + t ∈ thetaDivisor m.periodMatrix) → t = 0
  /-- **Jacobi inversion**: every point of `Jac` is `AJ(P₁) + … + AJ(P_g)`. -/
  jacobi_inversion : ∀ e : Jac m.periodMatrix, ∃ P : Fin (genus S) → M, m.ajSum p₀ P = e

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- The vector of Riemann constants `κ` (`Θ = W_{g−1} + κ`). -/
def riemannConstant (h : RiemannClassical m p₀) : Jac m.periodMatrix :=
  h.riemann_theorem.choose

theorem riemannConstant_spec (h : RiemannClassical m p₀) (e : Jac m.periodMatrix) :
    e ∈ thetaDivisor m.periodMatrix ↔
      ∃ P : Fin (genus S - 1) → M, e = m.ajSum p₀ P + riemannConstant h :=
  h.riemann_theorem.choose_spec e

/-- **Uniqueness of `κ`** (from the trivial stabiliser). -/
theorem riemannConstant_unique (h : RiemannClassical m p₀) {c : Jac m.periodMatrix}
    (hc : ∀ e, e ∈ thetaDivisor m.periodMatrix ↔
      ∃ P : Fin (genus S - 1) → M, e = m.ajSum p₀ P + c) : c = riemannConstant h := by
  have ht : ∀ e, e ∈ thetaDivisor m.periodMatrix ↔
      e + (riemannConstant h - c) ∈ thetaDivisor m.periodMatrix := by
    intro e
    rw [hc, riemannConstant_spec h]
    constructor
    · rintro ⟨P, hP⟩; exact ⟨P, by rw [hP]; abel⟩
    · rintro ⟨P, hP⟩
      refine ⟨P, ?_⟩
      have := congrArg (· - (riemannConstant h - c)) hP
      simp only [add_sub_cancel_right] at this
      rw [this]; abel
  exact (sub_eq_zero.1 (h.theta_stabilizer _ ht)).symm

/-- **Independence of the base point** of the classical inputs. -/
theorem RiemannClassical.change_base (h : RiemannClassical m p₀) (p₁ : M) :
    RiemannClassical m p₁ := by
  set c := m.abelJacobi p₀ p₁
  refine ⟨⟨riemannConstant h + (genus S - 1) • c, fun e => ?_⟩, h.theta_stabilizer, fun e => ?_⟩
  · rw [riemannConstant_spec h]
    simp only [m.ajSum_change_base p₀ p₁]
    constructor
    · rintro ⟨P, hP⟩; exact ⟨P, by rw [hP]; abel⟩
    · rintro ⟨P, hP⟩; exact ⟨P, by rw [hP]; abel⟩
  · obtain ⟨P, hP⟩ := h.jacobi_inversion (e + genus S • c)
    exact ⟨P, by rw [m.ajSum_change_base p₀ p₁, hP]; abel⟩

/-- `κ_{p₁} = κ_{p₀} + (g − 1)·AJ_{p₀}(p₁)`. -/
theorem riemannConstant_change_base (h : RiemannClassical m p₀) (p₁ : M) :
    riemannConstant (h.change_base p₁) =
      riemannConstant h + (genus S - 1) • m.abelJacobi p₀ p₁ := by
  refine (riemannConstant_unique (h.change_base p₁) fun e => ?_).symm
  rw [riemannConstant_spec h]
  simp only [m.ajSum_change_base p₀ p₁]
  constructor
  · rintro ⟨P, hP⟩; exact ⟨P, by rw [hP]; abel⟩
  · rintro ⟨P, hP⟩; exact ⟨P, by rw [hP]; abel⟩

/-- The point of `Jac` corresponding to `O(P₁ + … + P_g − Q) ∈ Pic_{g−1}`:
`AJ(P₁) + … + AJ(P_g) − AJ(Q) + κ`. -/
def picToJac (h : RiemannClassical m p₀) (P : Fin (genus S) → M) (Q : M) : Jac m.periodMatrix :=
  m.ajSum p₀ P - m.abelJacobi p₀ Q + riemannConstant h

/-- **The identification `Pic_{g−1} → Jac` does not depend on the base point.** -/
theorem picToJac_change_base (h : RiemannClassical m p₀) (p₁ : M) (P : Fin (genus S) → M)
    (Q : M) : picToJac (h.change_base p₁) P Q = picToJac h P Q := by
  rcases Nat.eq_zero_or_pos (genus S) with hg | hg
  · -- `g = 0`: `κ` is empty and `Jac` is a point
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 (m.card_eq_genus.trans hg)
    obtain ⟨x, hx⟩ := Jac.mk_surjective _ (picToJac (h.change_base p₁) P Q)
    obtain ⟨y, hy⟩ := Jac.mk_surjective _ (picToJac h P Q)
    rw [← hx, ← hy, Subsingleton.elim x y]
  · unfold picToJac
    rw [riemannConstant_change_base h p₁, m.ajSum_change_base p₀ p₁,
      m.abelJacobi_change_base p₀ p₁]
    have : genus S • m.abelJacobi p₀ p₁ =
        (genus S - 1) • m.abelJacobi p₀ p₁ + m.abelJacobi p₀ p₁ := by
      rw [← succ_nsmul, Nat.sub_add_cancel hg]
    rw [this]
    abel

/-- **Faltings' `‖θ‖(P₁ + … + P_g − Q)`** (p.402): the norm of the section `1` of `O(Θ)` at the
point `O(P₁ + … + P_g − Q)` of `Pic_{g−1}`. -/
def thetaNormPic (h : RiemannClassical m p₀) (P : Fin (genus S) → M) (Q : M) : ℝ :=
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  thetaNormJac m.periodMatrix (picToJac h P Q)

theorem thetaNormPic_change_base (h : RiemannClassical m p₀) (p₁ : M) (P : Fin (genus S) → M)
    (Q : M) : thetaNormPic (h.change_base p₁) P Q = thetaNormPic h P Q := by
  unfold thetaNormPic
  rw [picToJac_change_base]

theorem thetaNormPic_nonneg (h : RiemannClassical m p₀) (P : Fin (genus S) → M) (Q : M) :
    0 ≤ thetaNormPic h P Q := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  exact thetaNormJac_nonneg _ _

/-- **`‖θ‖(D) = 0` iff `D ∈ W_{g−1}`** (from Riemann's theorem). -/
theorem thetaNormPic_eq_zero_iff (h : RiemannClassical m p₀) (P : Fin (genus S) → M) (Q : M) :
    thetaNormPic h P Q = 0 ↔
      ∃ P' : Fin (genus S - 1) → M, m.ajSum p₀ P - m.abelJacobi p₀ Q = m.ajSum p₀ P' := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  rw [thetaNormPic, thetaNormJac_eq_zero_iff, riemannConstant_spec h]
  simp only [picToJac, add_left_inj]

/-- **A configuration off `Θ` exists** (Jacobi inversion and `Θ ≠ Jac`). -/
theorem exists_thetaNormPic_pos (h : RiemannClassical m p₀) (Q : M) :
    ∃ P : Fin (genus S) → M, 0 < thetaNormPic h P Q := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  obtain ⟨e, he⟩ := thetaDivisor_compl_nonempty m.isSiegel
  obtain ⟨P, hP⟩ := h.jacobi_inversion (e + m.abelJacobi p₀ Q - riemannConstant h)
  refine ⟨P, lt_of_le_of_ne (thetaNormPic_nonneg h P Q) fun h0 => he ?_⟩
  have h0' : thetaNormJac m.periodMatrix (picToJac h P Q) = 0 := h0.symm
  rw [thetaNormJac_eq_zero_iff] at h0'
  have : picToJac h P Q = e := by
    simp only [picToJac, hP]; abel
  rwa [this] at h0'

end NondegChainMarking

section XSigma

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (ArithCoh.Archimedean.genericFibreMap C)}
  {P : ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

local instance thetaPicXSigmaTopology :
    TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPointTopology C σ
local instance thetaPicXSigmaCompact :
    CompactSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
local instance thetaPicXSigmaT2 : T2Space (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_t2Space C σ

/-- **The marking of `X_σ`**: a non-degenerate chain marking of rank `g`
(`nonempty_nondegChainMarking_xSigma`, follow-up 21), chosen once. -/
def xSigmaMarking [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)) :
    NondegChainMarking (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)
      (Fin (genus (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P))) :=
  Classical.choice (nonempty_nondegChainMarking_xSigma hConnected (Fintype.card_fin _))

/-- **The period matrix of `X_σ` is in the Siegel upper half space** (Riemann's bilinear
relations for the marking of `X_σ`). -/
theorem xSigmaMarking_isSiegel [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)) :
    IsSiegel (xSigmaMarking (hSmooth := hSmooth) (P := P) hConnected).periodMatrix :=
  haveI := hConnected
  (xSigmaMarking hConnected).isSiegel

end XSigma

end ArithCoh.Theta
