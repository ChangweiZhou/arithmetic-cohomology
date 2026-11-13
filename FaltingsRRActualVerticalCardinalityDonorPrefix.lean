import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineResidue

/- Exact existing cardinality declarations omitted from the already-checked
finite-residue prefix. Bodies and original names are unchanged. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]
theorem originalFinitePrime_schemeResidueCard
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Nat.card ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) =
      Nat.card (𝓞 K ⧸ v.asIdeal) := by
  exact Nat.card_congr (originalFinitePrime_schemeResidueEquiv v).toEquiv


theorem originalVerticalComponent_anyLine_Hq_card_pow
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) (q : ℕ) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    Nat.card
        (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) =
      Nat.card k ^ Module.finrank k
        (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Module.Finite k
      (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) :=
    originalVerticalComponent_anyLine_Hq_finiteResidue C x v hx L hL q
  exact Module.natCard_eq_pow_finrank


end ArithCoh.Faltings.Calculus
#print axioms ArithCoh.Faltings.Calculus.originalFinitePrime_schemeResidueCard
#print axioms ArithCoh.Faltings.Calculus.originalVerticalComponent_anyLine_Hq_card_pow
