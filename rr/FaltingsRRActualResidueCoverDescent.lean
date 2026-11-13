import FaltingsRRActualResidueFixedImageLocalization
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Ideal.Maximal

/-! Clear the checked actual principal-chart localizations to descend the
SAME original residue H0/trace-dual lattice. All generic calculations private;
the intended public producer is the actual arithmetic-surface local-order
lattice equality,consumed immediately by its minimal finite determinant norm. -/
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueCoverDescent

private theorem clear_away_span {N S M : Type} [CommRing N] [CommRing S]
    [AddCommGroup M] [Module N M] [Algebra N S] [Module S M] [IsScalarTower N S M]
    (s : N) [IsLocalization.Away s S] (D : Submodule N M) (x : M)
    (hx : x ∈ Submodule.span S (D : Set M)) :
    ∃ n : ℕ,s^n • x ∈ D := by
  let f : M →ₗ[N] M := LinearMap.id
  letI : IsLocalizedModule (Submonoid.powers s) f :=
    isLocalizedModule_id (Submonoid.powers s) M S
  have he := Submodule.localized'_eq_span S (Submonoid.powers s) f D
  change D.localized' S (Submonoid.powers s) f = Submodule.span S ((fun m : M => m) '' (D : Set M)) at he
  have hid : (fun m : M => m) '' (D : Set M) = (D : Set M) := Set.image_id _
  rw [hid] at he
  rw [← he] at hx
  obtain ⟨m,hm,t,ht⟩ := hx
  obtain ⟨n,hn⟩ := t.property
  refine ⟨n,?_⟩
  have hc := IsLocalizedModule.mk'_cancel' f m t
  rw [ht] at hc
  change (t : N) • x = m at hc
  rw [← hn] at hc
  rw [hc]
  exact hm

private theorem clear_away_span_eq {N S M : Type} [CommRing N] [CommRing S]
    [AddCommGroup M] [Module N M] [Algebra N S] [Module S M] [IsScalarTower N S M]
    (s : N) [IsLocalization.Away s S] (W D : Submodule N M)
    (he : Submodule.span S (W : Set M) = Submodule.span S (D : Set M)) :
    (∀ x ∈ W,∃ n : ℕ,s^n • x ∈ D) ∧ (∀ x ∈ D,∃ n : ℕ,s^n • x ∈ W) := by
  constructor
  · intro x hx
    exact clear_away_span (S := S) s D x
      (he.le (Submodule.subset_span (R := S) (s := (W : Set M)) hx))
  · intro x hx
    exact clear_away_span (S := S) s W x
      (he.ge (Submodule.subset_span (R := S) (s := (D : Set M)) hx))

private theorem clear_away_raw_span_eq {N S M : Type} [CommRing N] [CommRing S]
    [AddCommGroup M] [Module N M] [Algebra N S] [Module S M] [IsScalarTower N S M]
    (s : N) [IsLocalization.Away s S] (T : Set M) (D : Submodule N M)
    (he : Submodule.span S T = Submodule.span S (D : Set M)) :
    (∀ x ∈ Submodule.span N T,∃ n : ℕ,s^n • x ∈ D) ∧
    (∀ x ∈ D,∃ n : ℕ,s^n • x ∈ Submodule.span N T) := by
  exact clear_away_span_eq (S := S) s (Submodule.span N T) D
    ((Submodule.span_span_of_tower N S T).trans he)

private theorem le_of_cover_powers {N M ι : Type} [CommRing N]
    [AddCommGroup M] [Module N M] (s : ι → N)
    (hcover : Ideal.span (Set.range s) = ⊤) (D W : Submodule N M)
    (hlocal : ∀ i x,x ∈ W → ∃ n : ℕ,s i ^ n • x ∈ D) : W ≤ D := by
  intro x hx
  by_contra hnot
  let I : Ideal N := D.comap (LinearMap.toSpanSingleton N M x)
  have hI : I ≠ ⊤ := by
    intro he
    have h1 : (1 : N) ∈ I := he ▸ Submodule.mem_top
    change (1 : N) • x ∈ D at h1
    exact hnot (by simpa only [one_smul] using h1)
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hI
  have hs : Set.range s ⊆ P := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn⟩ := hlocal i x hx
    have hp : s i ^ n ∈ P := hIP hn
    exact hP.isPrime.mem_of_pow_mem n hp
  have ht : P = ⊤ := top_unique (hcover ▸ Ideal.span_le.mpr hs)
  exact hP.ne_top ht

end ResidueCoverDescent


open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
attribute [local instance] actualBasicSectionsCoordinateAlgebra
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

attribute [local irreducible] actualHorizontalResidueH0Image actualHorizontalResidueH0ToGeneric
  actualHorizontalGlobalJacobianResidueLinear actualHorizontalGlobalJacobianResidue

/-- Descend all genuine principal charts to the WHOLE original arithmetic
local order. The lattice is the image of SAME original H0 and the trace dual
is of SAME finite arithmetic order;no principal-open finiteness is assumed. -/
private def actualResiduePrincipal_powerClearing
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥)
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] (a : ActualResiduePrincipalChart C E) := by
  let A := Localization.AtPrime P
  let N := A ⊗[𝓞 K] Γ(E.D,⊤)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  let ηN := actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P
  letI : Algebra N L := ηN.toRingHom.toAlgebra
  letI : IsScalarTower A N L := IsScalarTower.of_algebraMap_eq (fun x => (ηN.commutes x).symm)
  let e := actualHorizontalLocalTraceOrderEquiv C.toProjectiveFlatRelativeCurve E P
  letI : Algebra N B := e.toRingHom.toAlgebra
  letI : IsScalarTower N B L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let W : Submodule N L := Submodule.span N (actualHorizontalResidueH0Image C E k V hV hj ha : Set L)
  let D : Submodule N L := (Submodule.traceDual A K (1 : Submodule B L)).restrictScalars N
  let den : ActualResiduePrincipalChart C E → N := fun a =>
    Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := A) a.denominator
  have result : (∀ x ∈ W,∃ n : ℕ,den a ^ n • x ∈ D) ∧
      (∀ x ∈ D,∃ n : ℕ,den a ^ n • x ∈ W) := by
    let S := Localization.Away (den a)
    letI : CommRing S := actualResiduePrincipalOrderCommRing C E P (den a)
    let η := actualHorizontalNativePrincipalToGeneric C E P a.denominator a.denominator_ne_zero
    letI : Algebra S L := η.toRingHom.toAlgebra
    letI : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq (fun x => (η.commutes x).symm)
    letI : IsScalarTower N S L := IsScalarTower.of_algebraMap_eq (fun x =>
      (actualHorizontalNativePrincipalToGeneric_base C E P a.denominator a.denominator_ne_zero x).symm)
    have hraw := actualHorizontalFixedResidueH0Image_principal_traceDual C E P hP k V hV hj ha a
    exact ResidueCoverDescent.clear_away_raw_span_eq (N := N) (S := S) (M := L) (den a)
      (actualHorizontalResidueH0Image C E k V hV hj ha : Set L) D hraw
  exact result

def actualHorizontalResidueH0Image_localOrder_traceDual
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥)
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] := by
  let A := Localization.AtPrime P
  let N := A ⊗[𝓞 K] Γ(E.D,⊤)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  let ηN := actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P
  letI : Algebra N L := ηN.toRingHom.toAlgebra
  letI : IsScalarTower A N L := IsScalarTower.of_algebraMap_eq (fun x => (ηN.commutes x).symm)
  let e := actualHorizontalLocalTraceOrderEquiv C.toProjectiveFlatRelativeCurve E P
  letI : Algebra N B := e.toRingHom.toAlgebra
  letI : IsScalarTower N B L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let W : Submodule N L := Submodule.span N (actualHorizontalResidueH0Image C E k V hV hj ha : Set L)
  let D : Submodule N L := (Submodule.traceDual A K (1 : Submodule B L)).restrictScalars N
  let den : ActualResiduePrincipalChart C E → N := fun a =>
    Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := A) a.denominator
  have result : W = D := by
    have hcover : Ideal.span (Set.range den) = ⊤ := by
      change Ideal.span (Set.range
        ((Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := A) : Γ(E.D,⊤) →ₐ[𝓞 K] N) ∘
          (fun a : ActualResiduePrincipalChart C E => a.denominator))) = ⊤
      rw [Set.range_comp,← Ideal.map_span,actualResiduePrincipalChart_denominators_span C E,Ideal.map_top]
    have hboth (a : ActualResiduePrincipalChart C E) :
        (∀ x ∈ W,∃ n : ℕ,den a ^ n • x ∈ D) ∧
        (∀ x ∈ D,∃ n : ℕ,den a ^ n • x ∈ W) := by
      exact actualResiduePrincipal_powerClearing C E P hP k V hV hj ha a
    exact le_antisymm
      (ResidueCoverDescent.le_of_cover_powers den hcover D W (fun a x hx => (hboth a).1 x hx))
      (ResidueCoverDescent.le_of_cover_powers den hcover W D (fun a x hx => (hboth a).2 x hx))
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
