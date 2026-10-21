import GateBOriginalLocalValues

/-! Normalize the ORIGINAL local source over the SAME marked completed core,
using its actual generic coordinates and genuine local cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBOriginalLocalNormalization
open AffOrbicurve IntermediateField Iut.Anabelian
open GateBOriginalLocalCover GateBOriginalLocalValues

/-- Exact marked extension output; this is constructed, never an input. -/
def MarkedExtension
    {k Ω A B : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (z : Ω) (L : IntermediateField (K₀ k z) Ω)
    (ψA : A ≃ₐ[k] coordRing k z L) (value : B →ₐ[k] Ω) : Prop :=
  ∃ (L' : IntermediateField (K₀ k z) Ω) (_ : FiniteDimensional (K₀ k z) L')
    (h : L ≤ L') (ψB : B ≃ₐ[k] coordRing k z L'),
    (∀ b, ψB (f (ψA.symm b)) = ringMap z h b) ∧
    (∀ a, ((ψB a : L') : Ω) = value a)

private theorem normalize_marked_cover
    {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (C X : AffOrbicurve k) (φ : Hom X C)
    (z : Ω) (L : IntermediateField (K₀ k z) Ω) [FiniteDimensional (K₀ k z) L]
    (ψ : C.A ≃ₐ[k] coordRing k z L) (value : X.A →ₐ[k] Ω)
    (hinj : Function.Injective value)
    (hv : ∀ a, value (φ.f a) = ((ψ a : L) : Ω)) :
    MarkedExtension φ.f z L ψ value := by
  let g := φ.f.comp ψ.symm.toAlgHom
  have hg : Function.Injective g := φ.injective.comp ψ.symm.injective
  have hi : g.toRingHom.IsIntegral :=
    (ψ.symm.toRingHom.isIntegral_of_surjective ψ.symm.surjective).trans _ _ φ.isIntegral
  have hval : ∀ b, value (g b) = coordRingVal z b := by
    intro b
    change value (φ.f (ψ.symm b)) = _
    rw [hv, ψ.apply_symm_apply]
    rfl
  exact GateBMarkedNormalization.exists_marked_coordRing z _ g hg hi value hinj hval

open NumberField ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyOriginalFunctionClosure
open GateBCompletedCoreNormalization
variable (h27 : CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local notation "Ω" => FunctionClosure h27 D w

/-- The original completed-core normalization extends over the original local
source; every source coordinate is evaluated by its literal generic inclusion. -/
theorem exists_originalLocalNormalization
    (z : Ω) (Ll : IntermediateField (K₀ Kw z) Ω)
    [FiniteDimensional (K₀ Kw z) Ll]
    (ψl : LocalCoreRing D w ≃ₐ[Kw] coordRing Kw z Ll)
    (hψl : ∀ a, ((ψl a : Ll) : Ω) = completedCoreValue h27 D S w a) :
    MarkedExtension (originalLocalHom h27 D w).f z Ll ψl
      (realizeValue (localCurve h27 D w)) := by
  apply normalize_marked_cover _ _ (originalLocalHom h27 D w) z Ll ψl
    (realizeValue (localCurve h27 D w)) (realizeValue_injective _)
  intro a
  exact (originalLocalHom_value h27 D S w a).trans (hψl a).symm

end Iut.SourceFaithful.GateBOriginalLocalNormalization
#print axioms Iut.SourceFaithful.GateBOriginalLocalNormalization.exists_originalLocalNormalization
