module

public import RequestProject.Jorgenson.ForwardDeligneSerreActual

/-!
# Deligne Lemma 1.3 on X_σ, both degrees: assembly and the precise missing input

`ForwardDeligneSerreActual` proves the degree-one half of Lemma 1.3 on the actual surface
X_σ: `s₁ = (2i)⁻¹∫ α ∧ t` on `H¹(V) × H⁰(V')` is perfect and Hermitian with partner `eC⁻¹`,
where `H⁰(V') = ComplementaryL2` carries its actual L² metric (fibre metric `H⁻¹`).

Here the full determinant-level statement is assembled on X_σ:
`serreDetMap_deligneTorsionNorm` says that for *any* realization `(W₁, s₀, φ₀)` of
`H¹(X_σ, V')` with a Hermitian perfect degree-zero Serre pairing `H⁰(V) × H¹(V') → ℂ`, and
any value `det'(V')` equal to `det'(V)` (supplied, in the presence of a Serre/Hodge
intertwining of the two `∂̄`-complexes, by `zetaDet_serre`), Deligne's map (1.3.1)

  `det H•(X_σ, V) ⟶ det H•(X_σ, V') = ⋀^{h¹}H⁰(V') ⊗ (⋀^{h⁰}H¹(V'))^∨`

is an isometry from the actual `deligneTorsionNorm` to the torsion norm of `V'`. The source
side, the degree-one pairing and `H⁰(V')` are the actual branch objects; only `W₁ = H¹(V')`
with `s₀` and `det'(V')` are inputs.

## What is missing for the unconditional statement (precise)

All of the branch's X_σ cohomology (`ComplexFibreIntegratedH0/H1`, the frame partition `P`,
area density `A`, line metric `H`, the adjoint graph, the spectral zeta) is indexed by a
line *sheaf* `L : C.X.Modules`, through algebraic frames
`ModuleTrivialOn (complexLine C σ L) _` (`ComplexFibreLineFrameChartIndex`). To obtain
`H¹(X_σ, V')` by reuse one needs `V'` as such an object. The candidate exists:
`SerreLambda.arithmeticSerreTarget C L hL = omegaAdj C ⊗ L⁻¹` (LCI curves). What is not on
the branch is the comparison of its complex-fibre frames with the analytic model, namely

1. `complexLine C σ (sheafTensor M N) ≅ complexLine M ⊗ complexLine N` and the analogous
   statement for `lineInverse`, compatible with frame transitions (evaluated transitions
   multiply / invert);
2. the adjunction comparison on X_σ: evaluated frame transitions of
   `complexLine C σ (omegaAdj C)` equal the chart derivatives
   `deriv ((φ_i).symm.trans φ_j)` (the files `ComplexFibreCotangentSheafFrames` /
   `ComplexFibreCotangentJacobian` prove this for the complex-fibre Kähler sheaf, and record
   "the conormal determinant and omegaAdj comparison are separate obligations");
3. hence an identification `ComplexFibreComplementaryHolomorphicSections L ≅
   ComplexFibreIntegratedH0 (arithmeticSerreTarget L)` and, applying the existing degree-one
   theory to `L' = arithmeticSerreTarget L` (whose complementary line is `L` again, by 1–2),
   `H¹(V') ≅ conj H⁰(V)` with the Hermitian degree-zero pairing; plus a metric `H'` on `L'`
   built from `H⁻¹` and the area density `A` (needs 2 to transport `A` to a fibre metric
   on `omegaAdj`).

With 1–3 the hypotheses `hs0`, `hφ0` below are the degree-one theorem
`serreOneNormalized_isHermitian/isPerfPair` for `L'` (flipped), and `hdet` follows from
`zetaDet_serre` with `J₀ = ` metric conjugation and `J₁ = ` its degree-zero analogue. The
same comparison is needed to build `J₀, J₁` on actual forms of `V'` (the target complex of
`SerreHodgeIntertwining`), since `Ω^{0,q}(V')` is likewise not constructed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian ArithCoh.Archimedean
open scoped InnerProductSpace

namespace ArithCoh.Jorgenson.DeligneSerre

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance deligneDualAssemblyPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "IH0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "IH1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "W" => ComplementaryL2 C σ hSmooth L P A H
local notation "n0" => Module.finrank ℂ IH0
local notation "n1" => Module.finrank ℂ IH1
local notation "b0" => complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A H
local notation "b1" => complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A H

/-- `deligneTorsionNorm` is the abstract `torsionNorm` of the actual orthonormal bases and
the actual `det'`. -/
theorem deligneTorsionNorm_eq_torsionNorm
    (t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H) :
    DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t =
      torsionNorm b0 b1 (complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A H) t :=
  rfl

instance serreOneNormalized_isPerfPair_inst :
    (serreOneNormalized C σ hSmooth L P A H).IsPerfPair :=
  serreOneNormalized_isPerfPair C σ hSmooth L P A H

/-- **Deligne, Lemma 1.3 on X_σ (both degrees, assembled).** Let `W₁` (standing for
`H¹(X_σ, V')`) carry a Hermitian perfect degree-zero Serre pairing `s₀ : H⁰(V) × W₁ → ℂ`,
and let `det'(V') = det'(V)`. Then Deligne's (1.3.1), built from the actual degree-one
pairing `serreOneNormalized` and `s₀`, carries the actual analytic-torsion norm of
`det H•(X_σ,V)` to the torsion norm of `det H•(X_σ,V') = DetLine h¹ h⁰ H⁰(V') W₁`, whatever
orthonormal bases are used on the target and whatever bases are used to write the map. -/
theorem serreDetMap_deligneTorsionNorm {W1 : Type*} [NormedAddCommGroup W1]
    [InnerProductSpace ℂ W1] (s0 : IH0 →ₗ[ℂ] W1 →ₗ[ℂ] ℂ) [s0.IsPerfPair] {φ0 : W1 → IH0}
    (hφ0 : IsHermitianSerrePairing s0 φ0)
    (f0 : OrthonormalBasis (Fin n1) ℂ W) (f1 : OrthonormalBasis (Fin n0) ℂ W1)
    (c0 : Module.Basis (Fin n0) ℂ IH0) (c1 : Module.Basis (Fin n1) ℂ IH1) {detV' : ℝ}
    (hdet : detV' = complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A H)
    (t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H) :
    torsionNorm f0 f1 detV'
        (serreDetMapOfBases s0 (serreOneNormalized C σ hSmooth L P A H) c0 c1 t) =
      DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t := by
  rw [deligneTorsionNorm_eq_torsionNorm]
  exact serreDetMapOfBases_torsionNorm hφ0 (serreOneNormalized_isHermitian C σ hSmooth L P A H)
    b0 b1 f0 f1 c0 c1 hdet t

/-- The same, with the target metric on `H⁰(V')` named explicitly as the actual L² metric
with fibre metric `H⁻¹` (`complementaryL2_inner_eq`): the orthonormal basis `f0` of `W` is
orthonormal for `complementaryL2Pairing`. -/
theorem complementaryL2_orthonormal_actual (f0 : OrthonormalBasis (Fin n1) ℂ W) (i j : Fin n1) :
    complementaryL2Pairing C σ hSmooth L P H
        ((ComplementaryL2.toComp C σ hSmooth L P A H) (f0 i))
        ((ComplementaryL2.toComp C σ hSmooth L P A H) (f0 j)) =
      if i = j then 1 else 0 := by
  rw [← complementaryL2_inner_eq, orthonormal_iff_ite.mp f0.orthonormal i j]

end ArithCoh.Jorgenson.DeligneSerre
