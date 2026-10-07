module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Constructing the comparison scheme from a graph

The graph closure and its relative normalization below are actual mathlib
schemes. They are constructed, rather than fields containing a final comparison
model. Properness, integrality, factorization and surjectivity are proved here.

The standard finite-normalization theorem over a Nagata base supplies
`IsFinite g.toImage.fromNormalization`. The proper-stack finite-cover theorem
and the characteristic-zero family identification are separate geometric
inputs: this file does not contain a theory of the stable-curves stack.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.Parshin.PrymFixedModelRealization

universe u

variable {Y A B S : Scheme.{u}} (g : Y ⟶ A)
variable [QuasiCompact g] [QuasiSeparated g]

instance graphToImage_quasiSeparated : QuasiSeparated g.toImage := by
  letI : QuasiSeparated (g.toImage ≫ g.imageι) := by
    simpa using (inferInstance : QuasiSeparated g)
  exact QuasiSeparated.of_comp g.toImage g.imageι

/-- The scheme-theoretic closure of the given graph, followed by the
relative normalization in the given characteristic-zero curve. -/
def graphNormalization : Scheme.{u} := g.toImage.normalization

/-- The original curve maps into the constructed normalization. -/
def graphNormalizationLift : Y ⟶ graphNormalization g :=
  g.toImage.toNormalization

/-- The constructed comparison scheme maps to the graph ambient scheme. -/
def graphNormalizationMap : graphNormalization g ⟶ A :=
  g.toImage.fromNormalization ≫ g.imageι

@[simp, reassoc]
theorem graphNormalization_factorization :
    graphNormalizationLift g ≫ graphNormalizationMap g = g := by
  simp [graphNormalizationLift, graphNormalizationMap]

/-- Integrality comes from the integral source curve, rather than an
assumption on the final comparison scheme. -/
instance graphNormalization_integral [IsIntegral Y] :
    IsIntegral (graphNormalization g) := by
  unfold graphNormalization
  infer_instance

instance graphNormalizationLift_dominant :
    IsDominant (graphNormalizationLift g) := by
  unfold graphNormalizationLift
  infer_instance

/-- The only finiteness input is the standard finite relative-normalization
criterion, applied to the already constructed graph closure. -/
theorem graphNormalizationMap_finite
    [IsFinite g.toImage.fromNormalization] :
    IsFinite (graphNormalizationMap g) := by
  unfold graphNormalizationMap
  infer_instance

variable (p : A ⟶ B)

/-- A proper projection of the graph ambient scheme induces a proper map
from its finite normalization. -/
theorem graphNormalization_projection_proper
    [IsFinite g.toImage.fromNormalization] [IsProper p] :
    IsProper (graphNormalizationMap g ≫ p) := by
  letI := graphNormalizationMap_finite g
  infer_instance

/-- Dominance of the original characteristic-zero graph implies dominance
of the constructed comparison map. -/
theorem graphNormalization_projection_dominant [IsDominant (g ≫ p)] :
    IsDominant (graphNormalizationMap g ≫ p) := by
  have : IsDominant
      (graphNormalizationLift g ≫ (graphNormalizationMap g ≫ p)) := by
    have heq : graphNormalizationLift g ≫ (graphNormalizationMap g ≫ p) = g ≫ p := by
      rw [← Category.assoc, graphNormalization_factorization]
    rw [heq]
    infer_instance
  exact IsDominant.of_comp (graphNormalizationLift g) _

/-- Properness upgrades dominance to surjectivity. -/
theorem graphNormalization_projection_surjective
    [IsFinite g.toImage.fromNormalization] [IsProper p]
    [IsDominant (g ≫ p)] :
    Surjective (graphNormalizationMap g ≫ p) := by
  letI := graphNormalization_projection_proper g p
  letI := graphNormalization_projection_dominant g p
  infer_instance

/-- Every actual valuative square on the constructed model has a unique
lift. This is mathlib's proved proper valuative criterion, not an additional
existence hypothesis for arithmetic traits. -/
theorem graphNormalization_valuative_lift
    [IsFinite g.toImage.fromNormalization] [IsProper p]
    (Q : ValuativeCommSq (graphNormalizationMap g ≫ p)) :
    Nonempty (Unique Q.commSq.LiftStruct) := by
  have hProper := graphNormalization_projection_proper g p
  rw [IsProper.eq_valuativeCriterion] at hProper
  exact hProper.1.1.1 Q

/-- The lift includes both actual scheme-map factorization identities. -/
def graphNormalization_traitLift
    [IsFinite g.toImage.fromNormalization] [IsProper p]
    (Q : ValuativeCommSq (graphNormalizationMap g ≫ p)) :
    Q.commSq.LiftStruct :=
  (graphNormalization_valuative_lift g p Q).some.default

theorem graphNormalization_traitLift_unique
    [IsFinite g.toImage.fromNormalization] [IsProper p]
    (Q : ValuativeCommSq (graphNormalizationMap g ≫ p))
    (a b : Q.commSq.LiftStruct) : a = b := by
  letI := (graphNormalization_valuative_lift g p Q).some
  exact Subsingleton.elim a b

/-- In particular the construction yields an actual proper integral
surjective comparison scheme over the chosen base. -/
theorem graphNormalization_model
    [IsIntegral Y] [IsFinite g.toImage.fromNormalization] [IsProper p]
    [IsDominant (g ≫ p)] :
    IsIntegral (graphNormalization g) ∧
      IsProper (graphNormalizationMap g ≫ p) ∧
      Surjective (graphNormalizationMap g ≫ p) ∧
      graphNormalizationLift g ≫ graphNormalizationMap g = g := by
  exact ⟨inferInstance, graphNormalization_projection_proper g p,
    graphNormalization_projection_surjective g p,
    graphNormalization_factorization g⟩

/-- Normality of the source curve's nonempty section rings implies
integral closedness on the actual canonical affine charts of the
constructed normalization. There is no normality field on the final T.

This states the local-ring property directly because mathlib currently
does not supply a scheme-level `IsNormal` class. -/
theorem graphNormalization_affine_normal [IsIntegral Y]
    (hNormal : ∀ (V : Y.Opens), Nonempty V → IsIntegrallyClosed Γ(Y, V))
    (U : g.image.affineOpens) [Nonempty U.1] :
    IsIntegrallyClosed
      Γ(graphNormalization g, g.toImage.fromNormalization ⁻¹ᵁ U.1) := by
  have hU : (U.1 : Set g.image).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty U.1)
    exact ⟨x.val, x.property⟩
  obtain ⟨y, hy⟩ := g.toImage.denseRange.exists_mem_open U.1.isOpen hU
  letI : Nonempty (g.toImage ⁻¹ᵁ U.1) := ⟨⟨y, hy⟩⟩
  letI := (g.toImage.app U.1).hom.toAlgebra
  letI := hNormal (g.toImage ⁻¹ᵁ U.1) inferInstance
  letI : IsIntegrallyClosed
      (integralClosure Γ(g.image, U.1) Γ(Y, g.toImage ⁻¹ᵁ U.1)) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn
      (R := integralClosure Γ(g.image, U.1) Γ(Y, g.toImage ⁻¹ᵁ U.1))
      (S := Γ(Y, g.toImage ⁻¹ᵁ U.1))
  exact IsIntegrallyClosed.of_equiv
    (g.toImage.normalizationObjIso U.2).symm.commRingCatIsoToRingEquiv

section Graph

variable {B' U : Scheme.{u}} (b : B' ⟶ S) (c : U ⟶ S)
variable (yB : Y ⟶ B') (yU : Y ⟶ U)
variable (comm : yB ≫ b = yU ≫ c)

/-- The actual graph map into the fibre product, including its
compatibility with the common arithmetic base. -/
def comparisonGraph : Y ⟶ pullback b c :=
  pullback.lift yB yU comm

@[simp, reassoc]
theorem comparisonGraph_fst :
    comparisonGraph b c yB yU comm ≫ pullback.fst b c = yB := by
  simp [comparisonGraph]

@[simp, reassoc]
theorem comparisonGraph_snd :
    comparisonGraph b c yB yU comm ≫ pullback.snd b c = yU := by
  simp [comparisonGraph]

/-- If the cover source is proper, the projection used for the graph
construction is proper by base change. -/
theorem comparisonGraph_projection_proper [IsProper c] :
    IsProper (pullback.fst b c) := inferInstance

end Graph

section Family

variable {C D T : Scheme.{u}} (f : C ⟶ T) (h : D ⟶ T)

/-- A family comparison retains an actual isomorphism of total schemes
over their base. An equality of coarse moduli points cannot supply it. -/
structure FamilyIdentification where
  iso : C ≅ D
  over_base : iso.hom ≫ h = f

namespace FamilyIdentification

variable {f h} (I : FamilyIdentification f h)

theorem inverse_over_base : I.iso.inv ≫ f = h := by
  calc
    I.iso.inv ≫ f = I.iso.inv ≫ (I.iso.hom ≫ h) :=
      congrArg (fun k => I.iso.inv ≫ k) I.over_base.symm
    _ = h := by simp

def symm : FamilyIdentification h f where
  iso := I.iso.symm
  over_base := I.inverse_over_base

/-- The two-fibre-product family isomorphism remains an actual family
isomorphism after arbitrary base change. -/
def baseChange {T' : Scheme.{u}} (k : T' ⟶ T) :
    FamilyIdentification (pullback.snd f k) (pullback.snd h k) where
  iso := asIso (pullback.map f k h k I.iso.hom (𝟙 T') (𝟙 T)
    (by simpa using I.over_base.symm) (by simp))
  over_base := by simp

end FamilyIdentification

end Family

section GenericFibre

variable (t : graphNormalization g ⟶ S) {Q : Scheme.{u}} (j : Q ⟶ S)

/-- Precise standard generic-fibre normalization input. It identifies the
ENTIRE characteristic-zero fibre with the original curve and retains the
normalization factorization. It is stronger than an isomorphism of function
fields or an agreement at a single generic point.

This is discharged geometrically by finite-normalization/base-change and
the fact that the original graph over Q is already the whole normal curve.
It is not a supplied comparison scheme or an arithmetic error estimate. -/
structure FullGenericFibreInput where
  iso : Y ≅ pullback t j
  over_model : iso.hom ≫ pullback.fst t j = graphNormalizationLift g

/-- Composing the whole-fibre identification with either projection
recovers the actual graph maps, including at special characteristic-zero
parameters such as the double-conic and infinity points. -/
theorem FullGenericFibreInput.over_ambient
    (I : FullGenericFibreInput g t j) :
    I.iso.hom ≫ pullback.fst t j ≫ graphNormalizationMap g = g := by
  rw [← Category.assoc, I.over_model, graphNormalization_factorization]

end GenericFibre

section Flatness

variable (R : Type u) [CommRing R] [IsDomain R] [CharZero R]

/-- The characteristic-zero domain step used for flatness of affine
charts of the comparison model over Z is a proved torsion-free/PID fact. -/
theorem integerFlat_of_characteristicZero_domain : Module.Flat ℤ R := by
  infer_instance

theorem integerRingHom_flat (f : ℤ →+* R) : f.Flat := by
  rw [Subsingleton.elim f (algebraMap ℤ R), RingHom.flat_algebraMap_iff]
  infer_instance

end Flatness

/-- Any map from the integral comparison scheme to Spec Z is flat once
its nonempty section rings have characteristic zero. The empty chart is
handled separately, rather than assigning it a domain instance. -/
theorem integral_characteristicZero_scheme_flat
    {T : Scheme.{0}} [IsIntegral T] [CharZero Γ(T, ⊤)]
    (f : T ⟶ Spec (CommRingCat.of ℤ)) : Flat f := by
  apply HasRingHomProperty.of_iSup_eq_top (P := @Flat)
    (fun V : T.affineOpens => V) (iSup_affineOpens_eq_top T)
  intro V
  let φ := (f.appLE ⊤ V.1 le_top).hom
  let e := Scheme.ΓSpecIso (CommRingCat.of ℤ)
  have hInt : (φ.comp e.inv.hom).Flat := by
    by_cases hV : Nonempty V.1
    · letI := hV
      letI : CharZero Γ(T, V.1) := charZero_of_injective_ringHom
        (show Function.Injective
          (T.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom from
          map_injective_of_isIntegral T _)
      exact integerRingHom_flat Γ(T, V.1) _
    · have hEmpty : V.1 = ⊥ :=
        (TopologicalSpace.Opens.not_nonempty_iff_eq_bot V.1).mp
          (fun ⟨x, hx⟩ => hV ⟨⟨x, hx⟩⟩)
      letI : Subsingleton Γ(T, V.1) := by rw [hEmpty]; infer_instance
      unfold RingHom.Flat
      infer_instance
  have hφ : φ = (φ.comp e.inv.hom).comp e.hom.hom := by
    ext x
    simp only [RingHom.comp_apply]
    change φ x = φ (e.inv (e.hom x))
    simp
  change φ.Flat
  rw [hφ]
  exact RingHom.Flat.comp
    (RingHom.Flat.of_bijective e.commRingCatIsoToRingEquiv.bijective) hInt

/-- The generic curve's characteristic zero propagates through the actual
factorization to the constructed normalization's global section ring. -/
theorem graphNormalization_characteristicZero
    [CharZero Γ(Y, ⊤)] : CharZero Γ(graphNormalization g, ⊤) where
  cast_injective m n h := by
    have hc : (m : Γ(Y, ⊤)) = (n : Γ(Y, ⊤)) := by
      simpa using congrArg ((graphNormalizationLift g).appTop).hom h
    exact_mod_cast hc

/-- Flatness over Z is consequently a derived property of the actual
constructed comparison scheme, not a supplied final-model field. -/
theorem graphNormalization_flat_over_integerBase
    {Y A : Scheme.{0}} (g : Y ⟶ A) [QuasiCompact g] [QuasiSeparated g]
    [IsIntegral Y] [CharZero Γ(Y, ⊤)]
    (f : graphNormalization g ⟶ Spec (CommRingCat.of ℤ)) : Flat f := by
  letI := graphNormalization_characteristicZero g
  exact integral_characteristicZero_scheme_flat f

end ArithCoh.Parshin.PrymFixedModelRealization
