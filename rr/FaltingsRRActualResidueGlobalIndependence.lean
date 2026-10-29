import FaltingsRRActualResidueRestriction

/-! The ORIGINAL global residue map is independent of all affine charts.
Actual common basic refinements are produced at the original divisor's generic
point. Consumed by global trace-dual lattice descent and finite norm in the
intrinsic arithmetic-surface Faltings–Riemann–Roch endpoint. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local notation "P" => space (𝓞 K) C.dimension
local instance : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- A global original section has the SAME residue on every nonempty
smaller affine ambient chart. -/
theorem actualHorizontalGlobalJacobianResidue_restrict (k : actualResidueFrameIndex C)
    (V W : (P).affineOpens) (h : W.1 ≤ V.1)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ W.1)]
    (s : Γ(actualHorizontalResidueRestriction C E,⊤)) :
    actualHorizontalGlobalJacobianResidue C E k W ((C.embedding.preimage_mono h).trans hV)
      (h.trans hj) (h.trans ha) s =
    actualHorizontalGlobalJacobianResidue C E k V hV hj ha s := by
  let F := actualHorizontalResidueRestriction C E
  have hres : F.presheaf.map (homOfLE ((E.ι ≫ C.embedding).preimage_mono h)).op
      (F.presheaf.map (homOfLE (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V.1 ≤ ⊤)).op s) =
      F.presheaf.map (homOfLE (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ W.1 ≤ ⊤)).op s := by
    change (F.presheaf.map (homOfLE (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V.1 ≤ ⊤)).op ≫
      F.presheaf.map (homOfLE ((E.ι ≫ C.embedding).preimage_mono h)).op) s = _
    rw [← Functor.map_comp]
    rfl
  have hρ := ResidueRestriction.actualHorizontalLocalJacobianResidue_restrict C E k V W h hV hj ha
    (F.presheaf.map (homOfLE le_top).op s)
  rw [hres] at hρ
  exact hρ

/-- The actual global residue map is independent of ALL choices of normal,
PN,Cartier and ambient affine chart. No overlap/refinement premise is supplied. -/
theorem actualHorizontalGlobalJacobianResidue_independent
    (i l : actualResidueFrameIndex C) (V V' : (P).affineOpens)
    (hi : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E i)
    (hl : C.embedding ⁻¹ᵁ V'.1 ≤ actualResidueFrameOpen C E l)
    (hji : V.1 ≤ C.regularImmersion.U i.1) (hjl : V'.1 ≤ C.regularImmersion.U l.1)
    (hai : V.1 ≤ standardOpen (𝓞 K) C.dimension i.2.1)
    (hal : V'.1 ≤ standardOpen (𝓞 K) C.dimension l.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V'.1)]
    (s : Γ(actualHorizontalResidueRestriction C E,⊤)) :
    actualHorizontalGlobalJacobianResidue C E i V hi hji hai s =
      actualHorizontalGlobalJacobianResidue C E l V' hl hjl hal s := by
  let f := E.ι ≫ C.embedding
  have hgen (U : E.D.Opens) [Nonempty U] : genericPoint E.D ∈ U :=
    ((genericPoint_spec E.D).mem_open_set_iff U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty U))
  have hp : f (genericPoint E.D) ∈ V.1 ⊓ V'.1 := ⟨hgen (f ⁻¹ᵁ V.1),hgen (f ⁻¹ᵁ V'.1)⟩
  obtain ⟨g,hg,hpg⟩ := V.2.exists_basicOpen_le
    (⟨f (genericPoint E.D),hp⟩ : ↥(V.1 ⊓ V'.1)) hp.1
  let W : (P).affineOpens := ⟨(P).basicOpen g,V.2.basicOpen g⟩
  have hW : W.1 ≤ V.1 := hg.trans inf_le_left
  have hW' : W.1 ≤ V'.1 := hg.trans inf_le_right
  letI : Nonempty (f ⁻¹ᵁ W.1) := ⟨⟨genericPoint E.D,hpg⟩⟩
  calc
    _ = actualHorizontalGlobalJacobianResidue C E i W
        ((C.embedding.preimage_mono hW).trans hi) (hW.trans hji) (hW.trans hai) s :=
      (actualHorizontalGlobalJacobianResidue_restrict C E i V W hW hi hji hai s).symm
    _ = actualHorizontalGlobalJacobianResidue C E l W
        ((C.embedding.preimage_mono hW').trans hl) (hW'.trans hjl) (hW'.trans hal) s := by
      exact actualHorizontalLocalJacobianResidue_chart C E i l W _ _ _ _ _ _
        ((actualHorizontalResidueRestriction C E).presheaf.map (homOfLE le_top).op s)
    _ = _ := actualHorizontalGlobalJacobianResidue_restrict C E l V' W hW' hl hjl hal s

/-- The image of the LITERAL original native residue H0 is independent of
ALL ambient affine and original frame choices. No alternate lattice is assumed. -/
theorem actualHorizontalResidueH0Image_independent
    (i l : actualResidueFrameIndex C) (V V' : (P).affineOpens)
    (hi : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E i)
    (hl : C.embedding ⁻¹ᵁ V'.1 ≤ actualResidueFrameOpen C E l)
    (hji : V.1 ≤ C.regularImmersion.U i.1) (hjl : V'.1 ≤ C.regularImmersion.U l.1)
    (hai : V.1 ≤ standardOpen (𝓞 K) C.dimension i.2.1)
    (hal : V'.1 ≤ standardOpen (𝓞 K) C.dimension l.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V'.1)] :
    actualHorizontalResidueH0Image C E i V hi hji hai =
      actualHorizontalResidueH0Image C E l V' hl hjl hal := by
  apply SetLike.coe_injective
  rw [actualHorizontalResidueH0Image_coe_eq_global,actualHorizontalResidueH0Image_coe_eq_global]
  apply congrArg Set.range
  funext s
  exact actualHorizontalGlobalJacobianResidue_independent C E i l V V' hi hl hji hjl hai hal s

end ArithCoh.Faltings.RiemannRochConstruction
