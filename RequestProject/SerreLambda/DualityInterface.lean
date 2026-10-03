module

public import RequestProject.DRR.Formality
public import RequestProject.DRR.ProjectAdapter
public import RequestProject.SerreLambda.ArithmeticModelComparison

/-!
# The exact contract the geometric duality theorem must meet (class level)

Over a Dedekind domain a chain-level quasi-isomorphism from the ordinary reversed dual of a
finite projective two-term complex is available as soon as there are module-level isomorphisms
of its two cohomology modules. Hence, for the chosen-embedding derived Serre duality, the
geometric theorem has to supply exactly two ordinary module isomorphisms; the chain map is then
automatic and the Picard-class equality follows from the accepted S5C endpoint.

Nothing here constructs a geometric duality map. The isomorphisms are explicit arguments, not a
structure field and not a proposition named after duality. The classes are in `Pic`; no canonical
determinant-line isomorphism is produced.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.DRR

section Algebra

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Projective R P0]
  [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0]
  [Module.Finite R Q1] [Module.Projective R Q1]

/-- The kernel of the ordinary reversed dual is the dual of the cokernel: `H⁻¹(RHom(P,R)) =
Hom(H¹(P), R)`. -/
def dualD_ker_equiv (d : P0 →ₗ[R] P1) :
    ArithCoh.TwoTermH0 (dualD d) ≃ₗ[R] Module.Dual R (ArithCoh.TwoTermH1 d) := by
  refine (LinearEquiv.ofEq _ (LinearMap.range d).dualAnnihilator ?_).trans
    (Submodule.dualQuotEquivDualAnnihilator (LinearMap.range d)).symm
  ext φ
  simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h x
    have := congrArg (fun g => g x) h
    simpa using this
  · intro h
    ext x
    simpa using h x

/-- **Contract of the chosen-embedding derived Serre map, class-level form.** Two module
isomorphisms on cohomology produce the chain-level quasi-isomorphism of the formality lemma. -/
theorem exists_duality_qiso_of_cohomology_equivs {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
    (e0 : ArithCoh.TwoTermH0 (dualD dP) ≃ₗ[R] ArithCoh.TwoTermH0 dQ)
    (e1 : ArithCoh.TwoTermH1 (dualD dP) ≃ₗ[R] ArithCoh.TwoTermH1 dQ) :
    ∃ u : ArithCoh.TwoTermHom (dualD dP) dQ, ArithCoh.IsQuasiIso u :=
  exists_quasiIso_of_cohomology_equiv e0 e1

/-- Conditional SERRE-λ at the level of `Pic R`, from module isomorphisms alone. -/
theorem lambdaClass_eq_of_cohomology_duality_equivs {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
    (e0 : ArithCoh.TwoTermH0 (dualD dP) ≃ₗ[R] ArithCoh.TwoTermH0 dQ)
    (e1 : ArithCoh.TwoTermH1 (dualD dP) ≃ₗ[R] ArithCoh.TwoTermH1 dQ) :
    lambdaClass K dQ = lambdaClass K dP := by
  obtain ⟨u, hu⟩ := exists_duality_qiso_of_cohomology_equivs e0 e1
  exact lambdaClass_eq_of_duality_qiso u hu

end Algebra

end ArithCoh.DRR

namespace ArithCoh.SerreLambda

open NumberField ArithCoh ArithCoh.Curves ArithCoh.DRR

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  {L L' : C.X.Modules} {𝔘 𝔙 : FiniteAffineCover C.X}

/-- **The S6B contract for the arithmetic curve.** Let `M` be a finite projective model of
`RΓ(X, L)` and `N` one of `RΓ(X, L')`, for the geometric `𝓞_K`-models of two atlases. A duality
`Hom(H¹(X,L), 𝓞_K) ≃ H⁰(X,L')` in top degree and an isomorphism of the degree-one cohomology of the
reversed dual of `M` with `H¹(X,L')` give equality of determinant classes. -/
theorem modelLambdaClass_eq_of_duality_data
    (A : LineBundleAtlas L 𝔘) (B : LineBundleAtlas L' 𝔙)
    (M : OKGeomModel (baseHom C.f) L 𝔘) (N : OKGeomModel (baseHom C.f) L' 𝔙)
    (a0 : Module.Dual (𝓞 K) (HR (baseHom C.f) L 1) ≃ₗ[𝓞 K] HR (baseHom C.f) L' 0)
    (a1 : TwoTermH1 (dualD M.d) ≃ₗ[𝓞 K] HR (baseHom C.f) L' 1) :
    modelLambdaClass K N = modelLambdaClass K M := by
  obtain ⟨e0⟩ : Nonempty (TwoTermH0 (dualD M.d) ≃ₗ[𝓞 K] TwoTermH0 N.d) :=
    ⟨(dualD_ker_equiv M.d).trans
      ((M.H1_sheaf A).dualMap.symm.trans (a0.trans (N.H0_sheaf).symm))⟩
  obtain ⟨e1⟩ : Nonempty (TwoTermH1 (dualD M.d) ≃ₗ[𝓞 K] TwoTermH1 N.d) :=
    ⟨a1.trans (N.H1_sheaf B).symm⟩
  exact lambdaClass_eq_of_cohomology_duality_equivs (K := K) e0 e1

end ArithCoh.SerreLambda
