module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentPrimeIdeal
public import RequestProject.Faltings.Calculus.ClosedImmersionAffineOpenStalkKernel
public import Mathlib.RingTheory.Ideal.Height

/-! The same native immersion stalk kernel is prime of height one.
No regularity, domain, dimension-two or Cartier assumption is supplied here. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)

/-- The original dimension-one stalk index is the height of its actual affine prime. -/
theorem originalHeightOne_affinePrime_height
    (U : C.X.Opens) (hU : IsAffineOpen U) (hxU : x.1 ∈ U) :
    (hU.primeIdealOf ⟨x.1,hxU⟩).asIdeal.height = 1 := by
  letI := C.X.presheaf.algebra_section_stalk ⟨x.1,hxU⟩
  letI := hU.isLocalization_stalk ⟨x.1,hxU⟩
  have h := IsLocalization.AtPrime.ringKrullDim_eq_height
    (hU.primeIdealOf ⟨x.1,hxU⟩).asIdeal (C.X.presheaf.stalk x.1)
  rw [x.2] at h
  exact WithBot.coe_eq_coe.mp h.symm

/-- The SAME native stalk-map kernel at any actual component point is a height-one prime. -/
theorem originalVerticalComponent_stalkKernel_prime_height
    (z : originalVerticalComponentScheme C x v hx) :
    (RingHom.ker ((originalVerticalComponentImmersion C x v hx).stalkMap z).hom).IsPrime ∧
    (RingHom.ker ((originalVerticalComponentImmersion C x v hx).stalkMap z).hom).height = 1 := by
  let i := originalVerticalComponentImmersion C x v hx
  letI := originalVerticalComponent_isClosedImmersion C x v hx
  have hxy : x.1 ⤳ i z := by
    apply specializes_iff_mem_closure.mpr
    rw [← originalVerticalComponentImmersion_range C x v hx]
    exact ⟨z,rfl⟩
  obtain ⟨U,hU,hyU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show i z ∈ (⊤ : C.X.Opens) from trivial)
  have hxU : x.1 ∈ U := hxy.mem_open U.2 hyU
  let p := (hU.primeIdealOf ⟨x.1,hxU⟩).asIdeal
  let q := (hU.primeIdealOf ⟨i z,hyU⟩).asIdeal
  have hpq : p ≤ q := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mpr
    apply hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
    simpa only [IsAffineOpen.fromSpec_primeIdealOf] using hxy
  letI := C.X.presheaf.algebra_section_stalk ⟨i z,hyU⟩
  letI := hU.isLocalization_stalk ⟨i z,hyU⟩
  have hk : RingHom.ker (i.stalkMap z).hom =
      p.map (algebraMap Γ(C.X,U) (C.X.presheaf.stalk (i z))) := by
    rw [closedImmersion_stalkMap_kernel_idealOn_affineOpen i U hU z hyU]
    rw [originalVerticalComponentImmersion_kernel_idealOn C x v hx U hU hxU]
    rfl
  change (RingHom.ker (i.stalkMap z).hom).IsPrime ∧ _
  rw [hk]
  refine ⟨Ideal.isPrime_map_of_isLocalizationAtPrime q hpq, ?_⟩
  have hd : Disjoint (q.primeCompl : Set Γ(C.X,U)) (p : Set Γ(C.X,U)) := by
    simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, hpq]
  rw [IsLocalization.height_map_of_disjoint q.primeCompl p hd]
  exact originalHeightOne_affinePrime_height C x U hU hxU
end ArithCoh.Faltings.Calculus
