module

public import RequestProject.BaseLinear.OKModel
public import RequestProject.Arith.QuasiIsoDuality
public import RequestProject.NumberField.Codifferent

/-!
# Round 4D (VIII–IX): codifferent duality for geometric `𝓞_K`-models, and its model independence

Let `K` be a number field, `δ : C⁰ →ₗ[𝓞_K] C¹` an `𝓞_K`-linear two-term complex (the case of
interest: the actual Čech complex of a line bundle on `X / Spec 𝓞_K`), and `M = [P⁰ → P¹]` a
finite projective `𝓞_K`-model of `δ` (`FiniteProjectiveModel`; for line bundles,
`OKGeomModel`).  The reversed dual `RHom_{𝓞_K}(P, d_K⁻¹)[1]` is the Round-1 complex
`P¹† → P⁰†`, `P† = Hom_{𝓞_K}(P, Dinv)`, `Dinv = Hom_ℤ(𝓞_K, ℤ)` — the actual number-field
codifferent of Round 4B (identified there with Mathlib's `FractionalIdeal.dual ℤ ℚ 1`).

* `revTerm_projective`, `revTerm_finite`: the terms `P^i† = Hom_{𝓞_K}(P^i, d_K⁻¹)` of the reversed
  dual are finite projective `𝓞_K`-modules (using the Round-4B theorem that `d_K⁻¹` is projective).
* **(B11)** `codiffDuality_h0/h1/h2` and `geometricModel_codifferentDuality`:
  `ContChar(H^i_cmp(P)) ≃+ H^{2-i}(RHom_{𝓞_K}(P, d_K⁻¹)[1])` for `i = 0, 1, 2`.  These are the
  **actual Round-1 maps** `compactCone_pontryagin_duality_h0/h1/h2` applied to the
  `𝓞_K`-linear differential `M.d`; the hypotheses of the Round-1 theorem (terms finite free over
  `ℤ`) are discharged by `free_int_of_projective`.  No `ℙ¹` specialisation.
* **(B12)** `geometricModel_codifferentDuality_independent`: for two `𝓞_K`-models `M`, `M'` and the
  comparison quasi-isomorphism `u : M → M'` (`projectiveModel_comparison`), the duality squares
  commute (Round-4A theorem `compactCone_duality_quasiIso_natural`) and the induced maps
  `H(u†) : H^{2-i}(M'†[1]) → H^{2-i}(M†[1])` are `𝓞_K`-linear isomorphisms
  (`revCmpEquiv0/1`).

This is **abstract** duality of the geometric model: the reversed dual `RHom(P_L, d_K⁻¹)[1]` is
not identified here with a cohomology model of `ω ⊗ L⁻¹ ⊗ d_K⁻¹` (Round 5).
-/

@[expose] public section

noncomputable section

open NumberField TensorProduct

namespace ArithCoh

variable {K : Type} [Field K] [NumberField K] {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1]
  [Module (𝓞 K) C0] [Module (𝓞 K) C1] {δ : C0 →ₗ[𝓞 K] C1}

/-- The codifferent `d_K⁻¹ = Dinv ℤ (𝓞 K)` is `𝓞_K`-torsion-free; this is deduced from the
Round-4B theorem that it is projective (`NF.dinv_projective`). -/
theorem dinv_isTorsionFree : Module.IsTorsionFree (𝓞 K) (Dinv ℤ (𝓞 K)) := by
  haveI := NF.dinv_projective K
  exact isTorsionFree_of_flat_dedekind

namespace FiniteProjectiveModel

variable (M : FiniteProjectiveModel (𝓞 K) δ)

/-- `Hom_{𝓞_K}(P, d_K⁻¹)` is torsion-free for any `𝓞_K`-module `P`. -/
theorem revTerm_isTorsionFree (P : Type) [AddCommGroup P] [Module (𝓞 K) P] :
    Module.IsTorsionFree (𝓞 K) (CodifferentDual ℤ (𝓞 K) P) := by
  haveI := dinv_isTorsionFree (K := K)
  refine ⟨fun r hr f g hfg => LinearMap.ext fun p => ?_⟩
  exact (Module.IsTorsionFree.isSMulRegular hr) (congrArg (fun h => h p) hfg)

/-- **The terms of `RHom_{𝓞_K}(P, d_K⁻¹)` are finite projective `𝓞_K`-modules.** -/
theorem revTerm_projective (P : Type) [AddCommGroup P] [Module (𝓞 K) P] [Module.Finite (𝓞 K) P]
    [Module.Projective (𝓞 K) P] : Module.Projective (𝓞 K) (CodifferentDual ℤ (𝓞 K) P) := by
  haveI := revTerm_isTorsionFree (K := K) P
  exact projective_of_finite_torsionFree_dedekind _

theorem revTerm_finite (P : Type) [AddCommGroup P] [Module (𝓞 K) P] [Module.Finite (𝓞 K) P]
    [Module.Projective (𝓞 K) P] : Module.Finite (𝓞 K) (CodifferentDual ℤ (𝓞 K) P) :=
  inferInstance

/-! ### (B11) -/

section Duality

variable [TopologicalSpace M.P0] [TopologicalSpace M.P1]

/-- **(B11), degree 0.** `ContChar(H⁰_cmp(P_L)) ≃+ H²(RHom(P_L, d_K⁻¹)[1]) = 0`. -/
def codiffDuality_h0 : ContChar (H0cmp (M.d.restrictScalars ℤ)) ≃+ RevH2 :=
  compactCone_pontryagin_duality_h0 (𝓞 K) M.d

/-- **(B11), degree 1.** `ContChar(H¹_cmp(P_L)) ≃+ H¹(RHom(P_L, d_K⁻¹)[1])`, torsion included. -/
def codiffDuality_h1 : ContChar (H1cmp (M.d.restrictScalars ℤ)) ≃+ RevH1 (𝓞 K) M.d :=
  compactCone_pontryagin_duality_h1 (𝓞 K) M.d

/-- **(B11), degree 2.** `ContChar(H²_cmp(P_L)) ≃+ H⁰(RHom(P_L, d_K⁻¹)[1])`. -/
def codiffDuality_h2 : ContChar (H2cmp (M.d.restrictScalars ℤ)) ≃+ RevH0 (𝓞 K) M.d :=
  compactCone_pontryagin_duality_h2 (𝓞 K) M.d

omit [TopologicalSpace M.P0] in
/-- The degree-1 duality is the Round-1 map: the class of `s ∈ P⁰†` gives the character
`[(q, x)] ↦ (s(·)(1))_ℝ(x) mod ℤ`. -/
theorem codiffDuality_h1_symm_apply (s : CodifferentDual ℤ (𝓞 K) M.P0)
    (z : Z1cmp (M.d.restrictScalars ℤ)) :
    (codiffDuality_h1 M).symm (Submodule.Quotient.mk s) (Submodule.Quotient.mk z) =
      ((realExt (codifferentDualEquiv s) z.1.2 : ℝ) : AddCircle (1 : ℝ)) :=
  compactCone_pontryagin_duality_h1_symm_apply (𝓞 K) M.d s z

/-- **(B11) Codifferent duality of a geometric `𝓞_K`-model.**  For every finite projective
`𝓞_K`-model `P_L = [P⁰ → P¹]` (no `ℙ¹` specialisation),

  `ContChar(H^i_cmp(P_L)) ≃+ H^{2-i}(RHom_{𝓞_K}(P_L, d_K⁻¹)[1])`   (`i = 0, 1, 2`),

by the actual Round-1 theorem `compactCone_pontryagin_duality` applied to `M.d`. -/
theorem geometricModel_codifferentDuality :
    Nonempty (ContChar (H0cmp (M.d.restrictScalars ℤ)) ≃+ RevH2) ∧
    Nonempty (ContChar (H1cmp (M.d.restrictScalars ℤ)) ≃+ RevH1 (𝓞 K) M.d) ∧
    Nonempty (ContChar (H2cmp (M.d.restrictScalars ℤ)) ≃+ RevH0 (𝓞 K) M.d) :=
  compactCone_pontryagin_duality (𝓞 K) M.d

end Duality

/-! ### (B12) Model independence -/

section Independence

variable (M' : FiniteProjectiveModel (𝓞 K) δ)

/-- The comparison `u : M → M'` induces an `𝓞_K`-linear isomorphism
`H¹(RHom(M', d_K⁻¹)[1]) ≃ H¹(RHom(M, d_K⁻¹)[1])` (the map `H¹(u†)`). -/
def revCmpEquiv1 [TopologicalSpace M.P1] [DiscreteTopology M.P1] [TopologicalSpace M'.P1]
    [DiscreteTopology M'.P1] : RevH1 (𝓞 K) M'.d ≃ₗ[𝓞 K] RevH1 (𝓞 K) M.d :=
  LinearEquiv.ofBijective _ (revH1Map_bijective (𝓞 K) (projectiveModel_comparison_isQuasiIso M M'))

/-- The comparison `u : M → M'` induces an `𝓞_K`-linear isomorphism
`H⁰(RHom(M', d_K⁻¹)[1]) ≃ H⁰(RHom(M, d_K⁻¹)[1])` (the map `H⁰(u†)`). -/
def revCmpEquiv0 : RevH0 (𝓞 K) M'.d ≃ₗ[𝓞 K] RevH0 (𝓞 K) M.d :=
  LinearEquiv.ofBijective _ (revH0Map_bijective (𝓞 K) (projectiveModel_comparison_isQuasiIso M M'))

variable [TopologicalSpace M.P0] [TopologicalSpace M'.P0] [TopologicalSpace M.P1]
  [DiscreteTopology M.P1] [TopologicalSpace M'.P1] [DiscreteTopology M'.P1]

omit [TopologicalSpace M'.P0] in
/-- **(B12) Model independence of the codifferent duality.**  For two finite projective
`𝓞_K`-models `M`, `M'` of the same complex and the comparison quasi-isomorphism
`u = projectiveModel_comparison M M'` (unique up to homotopy, B8):

* in degree 1, `Φ¹_M(χ ∘ u_*) = H¹(u†)(Φ¹_{M'}(χ))` for every continuous character `χ` of
  `H¹_cmp(M')`;
* in degree 2, `Φ²_M(χ ∘ u_*) = H⁰(u†)(Φ²_{M'}(χ))`;
* `χ ↦ χ ∘ u_*` is bijective in degrees 1, 2 and `H¹(u†)`, `H⁰(u†)` are `𝓞_K`-linear
  isomorphisms;
* in degree 0 both reversed groups are `0` (`RevH2 = PUnit`).

So the duality isomorphisms of `M` and `M'` correspond under the canonical comparisons; this is
the Round-4A naturality theorem `compactCone_duality_quasiIso_natural` applied to `u`. -/
theorem geometricModel_codifferentDuality_independent :
    (∀ χ, codiffDuality_h1 M (dualCompactConeEquiv1 (projectiveModel_comparison_isQuasiIso M M') χ)
      = revCmpEquiv1 M M' (codiffDuality_h1 M' χ)) ∧
    (∀ χ, codiffDuality_h2 M (dualCompactConeEquiv2 (projectiveModel_comparison_isQuasiIso M M') χ)
      = revCmpEquiv0 M M' (codiffDuality_h2 M' χ)) ∧
    Function.Bijective (projectiveModel_comparison M M').dualCmp1 ∧
    Function.Bijective (projectiveModel_comparison M M').dualCmp2 ∧
    (∀ χ χ' : ContChar (H0cmp (M.d.restrictScalars ℤ)), codiffDuality_h0 M χ = codiffDuality_h0 M χ') :=
  let h := compactCone_duality_quasiIso_natural (𝓞 K) (projectiveModel_comparison_isQuasiIso M M')
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ _ => Subsingleton.elim _ _⟩

omit [TopologicalSpace M.P0] [TopologicalSpace M'.P0] in
/-- The dual of the canonical compact-cone comparison `cmpEquiv1 M M'` is the map used in (B12). -/
theorem dualCompactConeEquiv1_apply (χ : ContChar (H1cmp (M'.d.restrictScalars ℤ)))
    (w : H1cmp (M.d.restrictScalars ℤ)) :
    dualCompactConeEquiv1 (projectiveModel_comparison_isQuasiIso M M') χ w = χ (cmpEquiv1 M M' w) :=
  rfl

end Independence

section Statements

variable (M' : FiniteProjectiveModel (𝓞 K) δ)

/-- The statement of (B11) for a model `M`, with the discrete topologies on the terms. -/
def CodiffDualityStatement : Prop :=
  letI : TopologicalSpace M.P0 := ⊥; letI : TopologicalSpace M.P1 := ⊥
  Nonempty (ContChar (H0cmp (M.d.restrictScalars ℤ)) ≃+ RevH2) ∧
  Nonempty (ContChar (H1cmp (M.d.restrictScalars ℤ)) ≃+ RevH1 (𝓞 K) M.d) ∧
  Nonempty (ContChar (H2cmp (M.d.restrictScalars ℤ)) ≃+ RevH0 (𝓞 K) M.d)

/-- The statement of (B12) for models `M`, `M'`, with the discrete topologies on the terms. -/
def CodiffIndependenceStatement : Prop :=
  letI : TopologicalSpace M.P0 := ⊥; letI : TopologicalSpace M.P1 := ⊥
  letI : TopologicalSpace M'.P0 := ⊥; letI : TopologicalSpace M'.P1 := ⊥
  haveI : DiscreteTopology M.P1 := ⟨rfl⟩; haveI : DiscreteTopology M'.P1 := ⟨rfl⟩
  (∀ χ, codiffDuality_h1 M (dualCompactConeEquiv1 (projectiveModel_comparison_isQuasiIso M M') χ)
      = revCmpEquiv1 M M' (codiffDuality_h1 M' χ)) ∧
  (∀ χ, codiffDuality_h2 M (dualCompactConeEquiv2 (projectiveModel_comparison_isQuasiIso M M') χ)
      = revCmpEquiv0 M M' (codiffDuality_h2 M' χ))

theorem codiffDualityStatement_holds : CodiffDualityStatement M := by
  letI : TopologicalSpace M.P0 := ⊥; letI : TopologicalSpace M.P1 := ⊥
  exact geometricModel_codifferentDuality M

theorem codiffIndependenceStatement_holds : CodiffIndependenceStatement M M' := by
  letI : TopologicalSpace M.P0 := ⊥; letI : TopologicalSpace M.P1 := ⊥
  letI : TopologicalSpace M'.P0 := ⊥; letI : TopologicalSpace M'.P1 := ⊥
  haveI : DiscreteTopology M.P1 := ⟨rfl⟩; haveI : DiscreteTopology M'.P1 := ⟨rfl⟩
  have h := geometricModel_codifferentDuality_independent M M'
  exact ⟨h.1, h.2.1⟩

end Statements

end FiniteProjectiveModel

end ArithCoh

namespace ArithCoh.Curves

open CategoryTheory AlgebraicGeometry

/-! ### The principal endpoint for relative curves -/

namespace ProperFlatRelativeCurve

variable {K : Type} [Field K] [NumberField K] (C : ProperFlatRelativeCurve K)
  {L : C.X.Modules} {𝔘 : FiniteAffineCover C.X}

/-- **Principal theorem of Round 4D.**  Let `f : X → Spec 𝓞_K` be a proper flat relative curve,
`L` an invertible sheaf with a trivialisation on each member of a finite affine cover `𝔘`, and
assume the C7 input in its `𝓞_K`-form (`H⁰(X, L)`, `H¹(X, L)` finite over `𝓞_K`).  Then there
is an `𝓞_K`-linear finite projective model `P_L → Č(𝔘, L)` (with `ker ≃ₗ[𝓞_K] H⁰(X, L)`,
`coker ≃ₗ[𝓞_K] H¹(X, L)`), and, with `H^i_ar(X, L) := H^i_cmp(P_L)` (discrete topologies on the
terms),

  `ContChar(H^i_ar(X, L)) ≃+ H^{2-i}(RHom_{𝓞_K}(P_L, d_K⁻¹)[1])`   (`i = 0, 1, 2`),

compatibly (B12) with the comparison to every other `𝓞_K`-model.  The only geometric hypothesis
beyond the setup is C7; the identification of the reversed dual with the dualizing sheaf is not
claimed. -/
theorem curve_OK_codifferentDuality (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite (𝓞 K) (HR (baseHom C.f) L 0))
    (h1 : Module.Finite (𝓞 K) (HR (baseHom C.f) L 1)) :
    ∃ M : OKGeomModel (baseHom C.f) L 𝔘,
      Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 0) ∧
      Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1) ∧
      FiniteProjectiveModel.CodiffDualityStatement M ∧
      ∀ M' : OKGeomModel (baseHom C.f) L 𝔘, FiniteProjectiveModel.CodiffIndependenceStatement M M' := by
  obtain ⟨M, e0, e1⟩ := C.curve_OKModel A h0 h1
  exact ⟨M, e0, e1, FiniteProjectiveModel.codiffDualityStatement_holds M,
    fun M' => FiniteProjectiveModel.codiffIndependenceStatement_holds M M'⟩

end ProperFlatRelativeCurve

end ArithCoh.Curves
