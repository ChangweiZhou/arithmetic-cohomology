import FaltingsRRActualResiduePrincipalPresentation
import FaltingsRRActualResidueJacobian

/-! Actual horizontal LCI quotient presentation. Immediate consumer: compose
with the native original principal-PN presentation, then localize/base change
to supply the square polynomial map/kernel of actual Tate primitivity.
The original Cartier lift, original equations and actual composite section
kernel are used; no polynomial or duality interface is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Private zero-generator quotient calculation, instantiated below with
original arithmetic-surface section maps and their produced LCI kernel. -/
private def quotientPresentationOfSurjective {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] (hs : Function.Surjective (algebraMap R S))
    (g : List R) (hg : RingHom.ker (algebraMap R S) = Ideal.ofList g) :
    Algebra.Presentation R S PEmpty (Fin g.length) := by
  let G := Algebra.Generators.ofSurjectiveAlgebraMap hs
  refine { toGenerators := G
           relation := fun i => MvPolynomial.C (g.get i)
           span_range_relation_eq_ker := ?_ }
  rw [G.ker_eq_ker_aeval_val]
  change Ideal.span (Set.range (fun i => MvPolynomial.C (g.get i))) =
    RingHom.ker (MvPolynomial.aeval (PEmpty.elim : PEmpty → S))
  let e : MvPolynomial PEmpty R ≃ₐ[R] R := MvPolynomial.isEmptyAlgEquiv R PEmpty
  have he : MvPolynomial.aeval (PEmpty.elim : PEmpty → S) =
      (Algebra.ofId R S).comp e.toAlgHom := by
    ext i
    exact i.elim
  rw [he]
  change Ideal.span (Set.range (fun i => MvPolynomial.C (g.get i))) =
    RingHom.ker ((algebraMap R S).comp e.toRingHom)
  rw [← RingHom.comap_ker, hg]
  have hspan : Ideal.span (Set.range g.get) = Ideal.ofList g := by
    rw [← ofList_ofFn_ideal, List.ofFn_get]
  rw [←hspan]
  simpa only [Ideal.map_span, ←Set.range_comp,
    MvPolynomial.isEmptyRingEquiv_symm_toRingHom] using
    (Ideal.map_symm (I := Ideal.span (Set.range g.get))
      (MvPolynomial.isEmptyRingEquiv R PEmpty))

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local instance actualQuotientEmbeddingClosed : IsClosedImmersion C.embedding := C.closed

/-- Native zero-generator quotient presentation by exactly dimension(C)
original equations, including the SAME actual Cartier lift. Normal-first
presentation order is explicit; comparison to quotient-first J retains its sign. -/
def actualHorizontalLCIQuotientPresentation (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1) :
    letI := ((E.ι ≫ C.embedding).app V.1).hom.toAlgebra
    Algebra.Presentation Γ(space (𝓞 K) C.dimension,V.1)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1) PEmpty (Fin C.dimension) := by
  letI := ((E.ι ≫ C.embedding).app V.1).hom.toAlgebra
  let ρ := ((space (𝓞 K) C.dimension).presheaf.map (homOfLE hj).op).hom
  let g := (C.regularImmersion.equations k.1).map ρ ++
    [actualResidueAmbientEquation C E k V hV]
  have hg := actualHorizontalResidueJacobian_LCIEquations C E k V hV hj
  have hsurj : Function.Surjective
      (algebraMap Γ(space (𝓞 K) C.dimension,V.1)
        Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) :=
    (E.ι ≫ C.embedding).app_surjective V.1 V.2
  let p := quotientPresentationOfSurjective hsurj g hg.2.1.symm
  exact p.reindex (Equiv.refl PEmpty) (finCongr hg.2.2.symm)

end ArithCoh.Faltings.RiemannRochConstruction
