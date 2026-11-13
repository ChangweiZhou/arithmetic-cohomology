import FaltingsRRActualFrozenConeCorrection
import FaltingsRRActualOriginalAtlasStalkFamilyAt
import RequestProject.SerreLambda.S3BSerreLocalBasis

/-! SOURCE ONLY / UNCOMPILED. The actual Serre affine neighbourhood at the
fixed original point, with the already chosen normal index k and point
chart i₀. The only refinement is an affine neighbourhood inside the same
normal/chart/original-line-frame intersection. No frame, equations,
Ext normalization, or point is replaced. The coefficient ring map is the
actual arithmetic germ followed by the original projection stalk map. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre ArithCoh.Projective TopologicalSpace
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "correction36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "signedCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "serreFrameAtlas%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualOriginalAtlasStalkFamilyAt
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "I" => immersionIdealSheaf (E).ι
local notation "y" => complexFibreι C₀ w.embedding xj
local instance : IsClosedImmersion C.embedding := C.closed

private theorem frozenSerreArithmeticAmbientPoint : πσ yj = C.embedding y := by
  simpa only [Scheme.Hom.comp_apply] using
    congrArg (fun f => f xj) (complexFibreProjectiveEmbedding_projection C₀ w.embedding)

private theorem frozenSerreArithmeticPoint_mem_originalChart :
    C.embedding y ∈ standardOpen (𝓞 K) C.dimension i₀ := by
  have h := (correction36% originalPointArithmetic_mem) C E w.embedding j₀
    (IsLocalRing.closedPoint (CommRingCat.of ℂ)) (by trivial)
  simpa only [correction36% originalPointArithmetic, correction36% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using h

/-- The existing admissible-affine-basis construction, with k, i₀ and y
fixed BEFORE refinement. No index is selected from a later trace value. -/
private theorem frozenOriginalSerreAffineFrame_exists :
    ∃ V : (P₀).Opens, ∃ d : SerreAffineFrameData C I (E).cartier V,
      d.index = (k, i₀, y) ∧ C.embedding y ∈ V := by
  classical
  let T := lineInverseCover I (E).cartier y
  have hyT : y ∈ T := ((E).cartier y).choose_spec.1
  obtain ⟨A, hA, hAT⟩ :=
    C.embedding.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp T.isOpen
  let O : (P₀).Opens := ⟨A, hA⟩
  have hOT : C.embedding ⁻¹ᵁ O = T := by
    apply SetLike.coe_injective
    exact hAT
  have hyO : C.embedding y ∈ O := by
    change y ∈ C.embedding ⁻¹ᵁ O
    rw [hOT]
    exact hyT
  have hyK : C.embedding y ∈ C.regularImmersion.U k := by
    rw [← frozenSerreArithmeticAmbientPoint C hregular hdim w p hp j]
    exact hk
  let W : (P₀).Opens := standardOpen (𝓞 K) C.dimension i₀ ⊓
    (C.regularImmersion.U k ⊓ O)
  have hyW : C.embedding y ∈ W :=
    ⟨frozenSerreArithmeticPoint_mem_originalChart C hregular hdim w p hp j, hyK, hyO⟩
  obtain ⟨V, hV, hyV, hVW⟩ :=
    (Opens.isBasis_iff_nbhd.mp (P₀).isBasis_affineOpens) hyW
  have hVT : C.embedding ⁻¹ᵁ V ≤ T := by
    rw [← hOT]
    exact C.embedding.preimage_mono (hVW.trans (inf_le_right.trans inf_le_right))
  exact ⟨V, {
    index := (k, i₀, y)
    affine := hV
    equations := hVW.trans (inf_le_right.trans inf_le_left)
    omega := hVW.trans inf_le_left
    line := hVT }, rfl, hyV⟩

/-- The actual refined affine neighbourhood of the fixed arithmetic point. -/
def actualRRFrozenOriginalSerreAffineOpen : (P₀).Opens :=
  (frozenOriginalSerreAffineFrame_exists C hregular hdim w p hp j k hk).choose
local notation "V" => actualRRFrozenOriginalSerreAffineOpen C hregular hdim w p hp j k hk

/-- The actual simultaneous original normal, omega and ideal-line frames. -/
def actualRRFrozenOriginalSerreAffineFrame : SerreAffineFrameData C I (E).cartier V :=
  (frozenOriginalSerreAffineFrame_exists C hregular hdim w p hp j k hk).choose_spec.choose
local notation "d" => actualRRFrozenOriginalSerreAffineFrame C hregular hdim w p hp j k hk

/-- All three frame indices are the fixed original ones. -/
theorem actualRRFrozenOriginalSerreAffineFrame_index : (d).index = (k, i₀, y) :=
  (frozenOriginalSerreAffineFrame_exists C hregular hdim w p hp j k hk).choose_spec.choose_spec.1

@[simp] theorem actualRRFrozenOriginalSerreAffineFrame_normalIndex : (d).index.1 = k := by
  rw [actualRRFrozenOriginalSerreAffineFrame_index]

@[simp] theorem actualRRFrozenOriginalSerreAffineFrame_pointChart : (d).index.2.1 = i₀ := by
  rw [actualRRFrozenOriginalSerreAffineFrame_index]

@[simp] theorem actualRRFrozenOriginalSerreAffineFrame_linePoint : (d).index.2.2 = y := by
  rw [actualRRFrozenOriginalSerreAffineFrame_index]

theorem actualRRFrozenOriginalSerreAffineOpen_isAffine : IsAffineOpen V := (d).affine

theorem actualRRFrozenOriginalSerreAffineOpen_le_originalChart :
    V ≤ standardOpen (𝓞 K) C.dimension i₀ := by
  simpa only [actualRRFrozenOriginalSerreAffineFrame_pointChart] using (d).omega

theorem actualRRFrozenOriginalSerreAffineOpen_le_originalAtlas :
    V ≤ C.regularImmersion.U k := by
  simpa only [actualRRFrozenOriginalSerreAffineFrame_normalIndex] using (d).equations

/-- Membership of the SAME arithmetic curve point, not just some point in V. -/
theorem actualRRFrozenOriginalSerreAffineOpen_mem : C.embedding y ∈ V :=
  (frozenOriginalSerreAffineFrame_exists C hregular hdim w p hp j k hk).choose_spec.choose_spec.2

/-- The SAME complex ambient point lies over the actual refined affine open. -/
theorem actualRRFrozenOriginalSerreAffineOpen_projection_mem : πσ yj ∈ V := by
  rw [frozenSerreArithmeticAmbientPoint C hregular hdim w p hp j]
  exact actualRRFrozenOriginalSerreAffineOpen_mem C hregular hdim w p hp j k hk

/-- Literal original projection/germ coefficient map on the adapted affine open. -/
def actualRRFrozenOriginalSerreAffineStalkMap : Γ(P₀,V) →+* B :=
  ((πσ).stalkMap yj).hom.comp ((P₀).presheaf.germ V (πσ yj)
    (actualRRFrozenOriginalSerreAffineOpen_projection_mem C hregular hdim w p hp j k hk)).hom
local notation "ψ" => actualRRFrozenOriginalSerreAffineStalkMap C hregular hdim w p hp j k hk

/-- The same coefficient map may be read as projection on sections followed
by the actual complex germ. This is only stalkMap/germ naturality. -/
theorem actualRRFrozenOriginalSerreAffineStalkMap_eq_section_germ :
    ψ = ((Pσ).presheaf.germ (πσ ⁻¹ᵁ V) yj
      (actualRRFrozenOriginalSerreAffineOpen_projection_mem C hregular hdim w p hp j k hk)).hom.comp
        ((πσ).app V).hom := by
  exact congrArg (fun f => (f).hom) (Scheme.Hom.germ_stalkMap πσ V yj
    (actualRRFrozenOriginalSerreAffineOpen_projection_mem C hregular hdim w p hp j k hk))

/-- Flatness of the actual coefficient map: the chosen affine germ is a
localization and the original ambient projection has its already proved flat stalk map. -/
theorem actualRRFrozenOriginalSerreAffineStalkMap_flat : (ψ).Flat := by
  let h := actualRRFrozenOriginalSerreAffineOpen_projection_mem C hregular hdim w p hp j k hk
  letI := (P₀).presheaf.algebra_section_stalk ⟨πσ yj, h⟩
  letI := (d).affine.isLocalization_stalk ⟨πσ yj, h⟩
  have hg : ((P₀).presheaf.germ V (πσ yj) h).hom.Flat := by
    change (algebraMap Γ(P₀,V) ((P₀).presheaf.stalk (πσ yj))).Flat
    apply RingHom.flat_algebraMap_iff.mpr
    exact IsLocalization.flat _ ((d).affine.primeIdealOf ⟨πσ yj, h⟩).asIdeal.primeCompl
  letI : Flat πσ := (serreFrameAtlas% originalAmbientProjection_flat) C w
  exact hg.comp (Flat.stalkMap πσ yj)

local notation "hVU" => actualRRFrozenOriginalSerreAffineOpen_le_originalAtlas
  C hregular hdim w p hp j k hk
local notation "fV" => atlasEquationFamilyOn C.regularImmersion k hVU
local notation "IV" => RingHom.ker (C.embedding.app V).hom

/-- Restricting an original normal-chart section and then taking the adapted
germ is the SAME original normal-chart germ. -/
theorem actualRRFrozenOriginalSerreAffineStalkMap_restrict_atlas (a : Γ(P₀,U)) :
    ψ ((P₀).presheaf.map (homOfLE hVU).op a) =
      actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk a := by
  change (πσ).stalkMap yj ((P₀).presheaf.germ V (πσ yj) _
      ((P₀).presheaf.map (homOfLE hVU).op a)) =
    (πσ).stalkMap yj ((P₀).presheaf.germ U (πσ yj) hk a)
  rw [(P₀).presheaf.germ_res_apply]

/-- The literal restricted old equation family maps to the already fixed
stalk family. The sole finite-index conversion is the original list length. -/
theorem actualRRFrozenOriginalSerreAffineStalkMap_equations :
    ψ ∘ fV = actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk := by
  funext a
  change ψ ((P₀).presheaf.map (homOfLE hVU).op
      (atlasEquationFamily C.regularImmersion k a)) = _
  rw [actualRRFrozenOriginalSerreAffineStalkMap_restrict_atlas]
  apply congrArg (actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk)
  have hcast (rs : List Γ(P₀,U)) (n : ℕ) (h : (rs).length = n) (b : Fin n) :
      fixedLengthEquationFamily rs n h b = (rs).get (Fin.cast h.symm b) := by
    subst n
    rfl
  exact hcast (C.regularImmersion.equations k) C.codimension
    (C.regularImmersion.length k) a

/-- The image family generates the kernel of the SAME complex embedding
stalk map, by the already proved original equation-family ideal theorem. -/
theorem actualRRFrozenOriginalSerreAffineStalkMap_equations_ideal :
    familyIdeal (ψ ∘ fV) = RingHom.ker ((iσ).stalkMap xj).hom := by
  rw [actualRRFrozenOriginalSerreAffineStalkMap_equations]
  exact actualRRFrozenOriginalStalkEquationsAt_ideal C hregular hdim w p hp j k hk

/-- The adapted affine equation ideal lies in the comap of the original
complex-stalk ideal. This is the exact quotient-map condition for base change. -/
theorem actualRRFrozenOriginalSerreAffineStalkMap_ideal_le_comap :
    IV ≤ (RingHom.ker ((iσ).stalkMap xj).hom).comap ψ := by
  rw [← atlasEquationFamilyOn_ideal C.regularImmersion k (d).affine hVU]
  apply Ideal.span_le.mpr
  rintro _ ⟨a, rfl⟩
  change ψ (fV a) ∈ RingHom.ker ((iσ).stalkMap xj).hom
  rw [← actualRRFrozenOriginalSerreAffineStalkMap_equations_ideal C hregular hdim w p hp j k hk]
  exact Ideal.subset_span ⟨a, rfl⟩

end ArithCoh.Faltings.RiemannRochConstruction
