import FaltingsRRActualResidueGlobalIndependence

/-! Actual principal charts whose denominators cover the ORIGINAL horizontal
support. Immediate consumer: descend checked local C-span trace-dual comparisons
to the SAME global native H0 lattice,then minimal norm in intrinsic Faltings–RR. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

/-- Genuine original principal chart data; existence at EVERY actual point is
proved below from the original LCI/Cartier construction. -/
structure ActualResiduePrincipalChart (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) where
  frame : actualResidueFrameIndex C
  first : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension frame.2.1)
  second : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen first)
  denominator : Γ(E.D,⊤)
  frame_le : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen second ≤ actualResidueFrameOpen C E frame
  normal_le : (space (𝓞 K) C.dimension).basicOpen second ≤ C.regularImmersion.U frame.1
  denominator_ne_zero : denominator ≠ 0
  preimage : (E.ι ≫ C.embedding) ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen second = E.D.basicOpen denominator
  nonempty : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen second)

variable (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Every ORIGINAL horizontal point belongs to a PRODUCED valid principal
residue chart;no cover,denominator or local residue interface is assumed. -/
theorem actualResiduePrincipalChart_exists (z : E.D) :
    ∃ a : ActualResiduePrincipalChart C E,z ∈ E.D.basicOpen a.denominator := by
  obtain ⟨k,f,s,g,hz,hV,hj,_ha,hs,_hl,hpre,_hJ⟩ :=
    actualHorizontalResidue_exists_globalBasicChart C E z
  refine ⟨⟨k,f,g,s,hV,hj,hs,hpre,⟨⟨z,hz⟩⟩⟩,?_⟩
  rw [← hpre]
  exact hz

/-- The produced genuine principal residue charts cover the entire ORIGINAL
finite horizontal support. -/
theorem actualResiduePrincipalChart_cover :
    (⨆ a : ActualResiduePrincipalChart C E,E.D.basicOpen a.denominator) = ⊤ := by
  apply top_unique
  intro z _hz
  obtain ⟨a,ha⟩ := actualResiduePrincipalChart_exists C E z
  exact Opens.mem_iSup.mpr ⟨a,ha⟩

/-- The SAME actual chart denominators generate the unit ideal of the
ORIGINAL coordinate ring;this is the cover certificate used for lattice descent. -/
theorem actualResiduePrincipalChart_denominators_span :
    Ideal.span (Set.range fun a : ActualResiduePrincipalChart C E => a.denominator) = ⊤ := by
  apply (isAffineOpen_top E.D).iSup_basicOpen_eq_self_iff.mp
  have h : (⨆ s : Set.range (fun a : ActualResiduePrincipalChart C E => a.denominator),
      E.D.basicOpen (s : Γ(E.D,⊤))) =
      (⨆ a : ActualResiduePrincipalChart C E,E.D.basicOpen a.denominator) := by
    apply le_antisymm
    · refine iSup_le ?_
      rintro ⟨s,⟨a,rfl⟩⟩
      exact le_iSup (fun a : ActualResiduePrincipalChart C E => E.D.basicOpen a.denominator) a
    · refine iSup_le fun a => ?_
      exact le_iSup_of_le ⟨a.denominator,⟨a,rfl⟩⟩ le_rfl
  rw [h,actualResiduePrincipalChart_cover]

end ArithCoh.Faltings.RiemannRochConstruction
