import FaltingsRRActualResidueCotangent

/-! Produced nonzero residue-Jacobian principal charts at every actual point
of the original finite horizontal Cartier divisor. Immediate consumer: local
residue/trace-dual determinant norm, then the approved arithmetic-surface RR.
Only one-point chart choice is made; no global standard-chart assumption. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Every ORIGINAL horizontal point has a produced original principal chart
with the SAME normalized frame, actual Cartier lift and nonzero signed Jacobian. -/
theorem actualHorizontalResidue_exists_nonzeroJacobianChart (z : E.D) :
    ∃ (k : actualResidueFrameIndex C)
      (f : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
        ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)),
      let V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens :=
        ⟨(ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f,
          (ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f⟩
      ∃ (hz : (E.ι ≫ C.embedding) z ∈ V.1)
        (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
        (hj : V.1 ≤ C.regularImmersion.U k.1)
        (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1),
        letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) := ⟨⟨z,hz⟩⟩
        actualHorizontalRationalResidueJacobian C E k V hV hj ha ≠ 0 := by
  letI : IsClosedImmersion C.embedding := C.closed
  let Y := ArithCoh.Projective.space (𝓞 K) C.dimension
  let x := E.ι z
  have hc : x ∈ ⨆ k, actualResidueFrameOpen C E k := by
    rw [actualResidueFrameOpen_covers]; trivial
  obtain ⟨k,hx⟩ := Opens.mem_iSup.mp hc
  obtain ⟨T,hT,hpre⟩ := C.embedding.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp
    (actualResidueFrameOpen C E k).isOpen
  let O : Y.Opens := ⟨T,hT⟩
  have hpreO : C.embedding ⁻¹ᵁ O = actualResidueFrameOpen C E k := by
    apply Opens.ext; exact hpre
  have hxO : C.embedding x ∈ O := by
    change x ∈ C.embedding ⁻¹ᵁ O
    rw [hpreO]; exact hx
  have hxj : C.embedding x ∈ C.regularImmersion.U k.1 := hx.1.1
  have hxi : C.embedding x ∈ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1 := hx.1.2
  obtain ⟨f,hfsub,hxf⟩ :=
    (ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension k.2.1).exists_basicOpen_le
      (⟨C.embedding x,⟨hxj,hxO⟩⟩ : ↥(C.regularImmersion.U k.1 ⊓ O)) hxi
  let V : Y.affineOpens := ⟨Y.basicOpen f,
    (ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f⟩
  have hz : (E.ι ≫ C.embedding) z ∈ V.1 := by
    simpa only [Scheme.Hom.comp_apply,x] using hxf
  have hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k := by
    rw [←hpreO]
    intro y hy
    exact (hfsub hy).2
  have hj : V.1 ≤ C.regularImmersion.U k.1 := hfsub.trans inf_le_left
  have ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1 := Y.basicOpen_le f
  refine ⟨k,f,hz,hV,hj,ha,?_⟩
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) := ⟨⟨z,hz⟩⟩
  exact actualHorizontalRationalResidueJacobian_ne_zero C E V k hV hj ha

end ArithCoh.Faltings.RiemannRochConstruction
