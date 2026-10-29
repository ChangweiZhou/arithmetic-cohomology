import FaltingsRRActualResidueH0Lattice
import FaltingsRRActualResidueJacobianAtlas
import Mathlib.Algebra.Module.Lattice

/-! The SAME original residue sections embed into the original horizontal
field through a genuine produced chart. Immediate consumer: their determinant
lattice in the minimal finite norm comparison for actualFaltingsRiemannRoch.
The map is not yet asserted independent of the chart or trace-dual. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Genuine residue sections are detected on every nonempty original open.
Only existing line frames, scalar restriction injectivity and sheaf separation
are used; no trace-dual or residue normalization premise is involved. -/
theorem actualHorizontalResidue_globalRestriction_injective
    (V : E.D.Opens) [Nonempty V] :
    Function.Injective ((actualHorizontalResidueRestriction C E).presheaf.map
      (homOfLE (le_top : V ≤ ⊤)).op) := by
  let F := actualHorizontalResidueRestriction C E
  let a := commonFrames F F (actualHorizontalResidueRestriction_locallyRankOne C E)
    (actualHorizontalResidueRestriction_locallyRankOne C E)
  intro s t h
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ a.U ⊤
    (fun _ => homOfLE le_top) (by rw [a.iSup_eq_top]) s t (fun x => ?_)
  letI : Nonempty (a.U x) := ⟨⟨x, a.mem x⟩⟩
  have hgen (U : E.D.Opens) [Nonempty U] : genericPoint E.D ∈ U :=
    ((genericPoint_spec E.D).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
  letI : Nonempty (a.U x ⊓ V : E.D.Opens) := ⟨⟨genericPoint E.D, hgen _, hgen _⟩⟩
  apply ((a.A x).e (a.U x) le_rfl).injective
  apply map_injective_of_isIntegral E.D (homOfLE (inf_le_left : a.U x ⊓ V ≤ a.U x))
  change resO inf_le_left _ = resO inf_le_left _
  rw [← (a.A x).res (a.U x) (a.U x ⊓ V) le_rfl inf_le_left,
      ← (a.A x).res (a.U x) (a.U x ⊓ V) le_rfl inf_le_left]
  congr 1
  change F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s =
    F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t at h
  have h' := congrArg (F.presheaf.map (homOfLE (inf_le_right : a.U x ⊓ V ≤ V)).op) h
  simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp] using h'

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- The original global section is restricted geometrically before applying
its SAME Cartier/Jacobian local residue formula. -/
def actualHorizontalGlobalJacobianResidue
    (s : Γ(actualHorizontalResidueRestriction C E,⊤)) :
    primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  actualHorizontalLocalJacobianResidue C E k V hV hj ha
    ((actualHorizontalResidueRestriction C E).presheaf.map (homOfLE le_top).op s)

/-- No global section is lost in the genuine local residue map. -/
theorem actualHorizontalGlobalJacobianResidue_injective :
    Function.Injective (actualHorizontalGlobalJacobianResidue C E k V hV hj ha) :=
  (actualHorizontalLocalJacobianResidue_injective C E V k hV hj ha).comp
    (actualHorizontalResidue_globalRestriction_injective C E _)

local instance actualResidueGlobalCoordinateAlgebra : Algebra (𝓞 K) Γ(E.D,⊤) :=
  coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance actualResidueGlobalGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance actualResidueGlobalGenericRightAlgebra : Algebra Γ(E.D,⊤)
    (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  Algebra.TensorProduct.rightAlgebra

/-- The actual global residue formula respects the SAME global divisor
coordinate algebra. Its normalization is still the actual signed Jacobian. -/
def actualHorizontalGlobalJacobianResidueLinear :
    Γ(actualHorizontalResidueRestriction C E,⊤) →ₗ[Γ(E.D,⊤)]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E where
  toFun := actualHorizontalGlobalJacobianResidue C E k V hV hj ha
  map_add' s t := by
    unfold actualHorizontalGlobalJacobianResidue actualHorizontalLocalJacobianResidue
      actualHorizontalResidueGenericCoefficientOn
    rw [map_add, map_add, map_add, add_div]
  map_smul' b s := by
    unfold actualHorizontalGlobalJacobianResidue actualHorizontalLocalJacobianResidue
      actualHorizontalResidueGenericCoefficientOn
    generalize actualHorizontalRationalResidueJacobian C E k V hV hj ha = j
    rw [moduleRes_smul, map_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    have hb : actualHorizontalOpenToGeneric C E ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
        (resO le_top b) =
        (Algebra.TensorProduct.includeRight : Γ(E.D,⊤) →ₐ[𝓞 K]
          primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) b :=
      actualHorizontalOpenToGeneric_global_restriction C E _ b
    rw [map_mul, hb, Algebra.smul_def]
    rw [mul_div_assoc]
    rw [Algebra.TensorProduct.algebraMap_eq_includeRight]
    simp only [moduleRes, AlgHom.coe_toRingHom]

attribute [local instance] RestrictScalars.moduleOrig

/-- The SAME native H0 is mapped to the original generic field, through the
checked original H0/sections equivalence and genuine local residue formula. -/
def actualHorizontalResidueH0ToGeneric :
    actualHorizontalResidueH0 C E →ₗ[𝓞 K]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  (((actualHorizontalGlobalJacobianResidueLinear C E k V hV hj ha).comp
    (rsLinearEquiv (𝓞 K) Γ(E.D,⊤) Γ(actualHorizontalResidueRestriction C E,⊤)).toLinearMap).restrictScalars (𝓞 K)).comp (actualHorizontalResidueH0SectionsEquiv C E).toLinearMap

/-- This native H0 embedding has no kernel. -/
theorem actualHorizontalResidueH0ToGeneric_injective :
    Function.Injective (actualHorizontalResidueH0ToGeneric C E k V hV hj ha) :=
  (actualHorizontalGlobalJacobianResidue_injective C E k V hV hj ha).comp
    ((rsLinearEquiv (𝓞 K) Γ(E.D,⊤) Γ(actualHorizontalResidueRestriction C E,⊤)).injective.comp
      (actualHorizontalResidueH0SectionsEquiv C E).injective)

/-- The residue lattice carrier is the image of the literal original H0,
not a separately chosen trace-dual model. Chart comparison remains a producer. -/
def actualHorizontalResidueH0Image :
    Submodule (𝓞 K) (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  (actualHorizontalResidueH0ToGeneric C E k V hV hj ha).range

/-- Its finite generation is inherited from the actual finite Cartier support. -/
theorem actualHorizontalResidueH0Image_finite :
    Module.Finite (𝓞 K) (actualHorizontalResidueH0Image C E k V hV hj ha) := by
  letI := actualHorizontalResidueH0_finite C E
  exact Module.Finite.range _

/-- The native H0 and its actual image retain the same integral module. -/
def actualHorizontalResidueH0ImageEquiv :
    actualHorizontalResidueH0 C E ≃ₗ[𝓞 K]
      actualHorizontalResidueH0Image C E k V hV hj ha :=
  LinearEquiv.ofInjective _ (actualHorizontalResidueH0ToGeneric_injective C E k V hV hj ha)

/-- The actual global residue image spans the SAME generic field over K.
Invertibility supplies a nonzero original section; the already checked SAME
horizontal coordinate order supplies its full K-span. -/
theorem actualHorizontalGlobalJacobianResidue_span :
    Submodule.span K (Set.range (actualHorizontalGlobalJacobianResidueLinear C E k V hV hj ha)) = ⊤ := by
  let B := Γ(E.D,⊤)
  let W := Γ(actualHorizontalResidueRestriction C E,⊤)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let φ : W →ₗ[B] L := actualHorizontalGlobalJacobianResidueLinear C E k V hV hj ha
  let U : Submodule K L := Submodule.span K (Set.range φ)
  haveI := actualHorizontalResidueSections_invertible C E
  haveI : Module.Invertible B W := Module.Invertible.congr
    (rsLinearEquiv (𝓞 K) B W)
  have hs : ∃ s : W, s ≠ 0 := by
    by_contra! h
    have h10 : (1 : B) = 0 := eq_of_smul_eq_smul (M := B) (α := W) (fun s => by simp [h s])
    exact one_ne_zero h10
  obtain ⟨s,hs⟩ := hs
  have hi : Function.Injective φ :=
    actualHorizontalGlobalJacobianResidue_injective C E k V hV hj ha
  have hx : φ s ≠ 0 := fun hz => hs (hi (hz.trans φ.map_zero.symm))
  have hmul : ∀ z ∈ Submodule.span K
      (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E : Set L), z * φ s ∈ U := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b,rfl⟩ := hz
      have hb : φ (b • s) =
          (Algebra.TensorProduct.includeRight : B →ₐ[𝓞 K] L).toRingHom b * φ s := by
        rw [map_smul, Algebra.smul_def, Algebra.TensorProduct.algebraMap_eq_includeRight]
        rfl
      rw [←hb]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => simpa only [zero_mul] using U.zero_mem
    | add x y hx hy ihx ihy => simpa only [add_mul] using U.add_mem ihx ihy
    | smul a x hx ih => simpa only [smul_mul_assoc] using U.smul_mem a ih
  apply top_unique
  intro y hy
  have h := hmul (y / φ s) (by rw [actualHorizontalTraceOrder_span]; trivial)
  simpa only [div_mul_cancel₀ y hx] using h

/-- The native H0 image is a full lattice in the SAME generic field. This is
an actual carrier result, not a residue/trace-dual equality or norm identity. -/
theorem actualHorizontalResidueH0Image_isLattice :
    Submodule.IsLattice K (actualHorizontalResidueH0Image C E k V hV hj ha) := by
  letI := actualHorizontalResidueH0_finite C E
  refine ⟨Submodule.fg_range _, ?_⟩
  change Submodule.span K (Set.range (actualHorizontalResidueH0ToGeneric C E k V hV hj ha)) = ⊤
  let e := actualHorizontalResidueH0SectionsEquiv C E
  let r := rsLinearEquiv (𝓞 K) Γ(E.D,⊤) Γ(actualHorizontalResidueRestriction C E,⊤)
  have hsurj : Function.Surjective (fun w => r (e w)) := r.surjective.comp e.surjective
  have hrange := hsurj.range_comp
    (actualHorizontalGlobalJacobianResidueLinear C E k V hV hj ha)
  rw [show Set.range (actualHorizontalResidueH0ToGeneric C E k V hV hj ha) =
    Set.range (actualHorizontalGlobalJacobianResidueLinear C E k V hV hj ha) from hrange]
  exact actualHorizontalGlobalJacobianResidue_span C E k V hV hj ha

end ArithCoh.Faltings.RiemannRochConstruction
