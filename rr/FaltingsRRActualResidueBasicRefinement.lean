import FaltingsRRActualResidueJacobianAtlas

/-! Actual original horizontal charts refine to GLOBAL divisor basic opens.
Immediate consumer: identify the original local quotient with localization of
SAME Γ(E,O), then A_p base change and actual principal-order Tate comparison.
The ambient localization lift is of a global E function, distinct from the
Cartier equation whose signed Jacobian defines the residue frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance actualBasicRefinementEmbeddingClosed : IsClosedImmersion C.embedding := C.closed

/-- Around every actual E point, produce an original standard principal
chart and a second genuine principal refinement whose E-preimage is EXACTLY
a basic open of the original GLOBAL divisor coordinate ring. The actual
Cartier Jacobian on the refined chart is nonzero without an hJ input. -/
theorem actualHorizontalResidue_exists_globalBasicChart (z : E.D) :
    ∃ (k : actualResidueFrameIndex C)
      (f : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
        ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1))
      (s : Γ(E.D,⊤)),
      let V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens :=
        ⟨(ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f,
          (ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f⟩
      ∃ (l : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1)),
        let Z : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens :=
          ⟨(ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen l,V.2.basicOpen l⟩
        ∃ (hz : (E.ι ≫ C.embedding) z ∈ Z.1)
          (hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k)
          (hj : Z.1 ≤ C.regularImmersion.U k.1)
          (ha : Z.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1),
          s ≠ 0 ∧
          (E.ι ≫ C.embedding).app V.1 l =
            E.D.presheaf.map (homOfLE (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V.1 ≤ ⊤)).op s ∧
          (E.ι ≫ C.embedding) ⁻¹ᵁ Z.1 = E.D.basicOpen s ∧
          (letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1) := ⟨⟨z,hz⟩⟩;
            actualHorizontalRationalResidueJacobian C E k Z hV hj ha ≠ 0) := by
  obtain ⟨k,f,hz0,hV0,hj0,ha0,_hJ0⟩ :=
    actualHorizontalResidue_exists_nonzeroJacobianChart C E z
  let Y := ArithCoh.Projective.space (𝓞 K) C.dimension
  let V : Y.affineOpens := ⟨Y.basicOpen f,
    (ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f⟩
  obtain ⟨s,hs,hzs⟩ := (isAffineOpen_top E.D).exists_basicOpen_le
    (⟨z,hz0⟩ : ↥((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) trivial
  obtain ⟨l,hl⟩ := (E.ι ≫ C.embedding).app_surjective V.1 V.2
    (E.D.presheaf.map (homOfLE (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V.1 ≤ ⊤)).op s)
  let Z : Y.affineOpens := ⟨Y.basicOpen l,V.2.basicOpen l⟩
  have hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ Z.1 = E.D.basicOpen s := by
    change (E.ι ≫ C.embedding) ⁻¹ᵁ Y.basicOpen l = _
    rw [Scheme.preimage_basicOpen,hl,E.D.basicOpen_res]
    exact inf_eq_right.mpr hs
  have hz : (E.ι ≫ C.embedding) z ∈ Z.1 := by
    change z ∈ (E.ι ≫ C.embedding) ⁻¹ᵁ Z.1
    rw [hpre]
    exact hzs
  have hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k :=
    (C.embedding.preimage_mono (Y.basicOpen_le l)).trans hV0
  have hj : Z.1 ≤ C.regularImmersion.U k.1 := (Y.basicOpen_le l).trans hj0
  have ha : Z.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1 :=
    (Y.basicOpen_le l).trans ha0
  have hs0 : s ≠ 0 := by
    intro he
    rw [he] at hzs
    simpa using hzs
  refine ⟨k,f,s,l,hz,hV,hj,ha,hs0,hl,hpre,?_⟩
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1) := ⟨⟨z,hz⟩⟩
  exact actualHorizontalRationalResidueJacobian_ne_zero C E Z k hV hj ha

end ArithCoh.Faltings.RiemannRochConstruction
