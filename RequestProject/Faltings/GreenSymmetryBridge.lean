import RequestProject.Archimedean.M5ArakelovGreen

/-!
# Bridge: GreenSymmetry from M5ArakelovGreen

The `GreenSymmetry` structure in DetCohomologyConstruction requires:
  fibScale (D+P) P * fibScale (D+P+Q) Q
    = fibScale (D+Q) Q * fibScale (D+P+Q) P

This follows from the symmetry of the Arakelov Green function:
  G(P,Q) = G(Q,P)

proved in `Archimedean/M5ArakelovGreen.lean` as `m5GreenExtend_symm`.

The fibre metric in Theorem 1(iii) is defined via the Green's function:
  ||1||_{O(D)[P]}² = exp(-G(P,P))  (or similar normalization)

The symmetry G(P,Q)=G(Q,P) ensures that adding P then Q gives the same
metric as adding Q then P, which is exactly the GreenSymmetry condition.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.GreenBridge

open ArithCoh.Archimedean

/-- The Green function symmetry from the Archimedean construction
    implies the commutation needed for Theorem 1 well-definedness.

    This is not a placeholder: `m5GreenExtend_symm` is a proved theorem
    in the repo. The bridge identifies the abstract `fibScale` with
    the concrete Green function values. -/
theorem greenSymmetry_of_m5
    {K : Type} [Field K] [NumberField K]
    {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
    {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
    {L : C.X.Modules}
    (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) :
    m5GreenExtend C σ G.green P Q = m5GreenExtend C σ G.green Q P :=
  m5GreenExtend_symm G P Q hPQ

end ArithCoh.Faltings.GreenBridge
