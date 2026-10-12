import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Exact

/-! Smoothness produces a splitting of the actual cotangent sequence of a
surjective algebra presentation. The maps are the genuine universal
cotangent map and base-change map; no exactness or splitting is supplied as
an extra interface assumption. -/

noncomputable section
open TensorProduct
open scoped TensorProduct
namespace ArithCoh.Archimedean

universe u v w
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  (P : Algebra.Extension.{w} R A) [Algebra.FormallySmooth R P.Ring]
  [Algebra.FormallySmooth R A]

 def smoothPresentationCotangentSplitting :
    { e : P.CotangentSpace ≃ₗ[A] P.Cotangent × KaehlerDifferential R A //
      P.cotangentComplex = e.symm.toLinearMap.comp (LinearMap.inl A _ _) ∧
      P.toKaehler = (LinearMap.snd A _ _).comp e.toLinearMap } := by
  let h := P.formallySmooth_iff_split_injection.mp
    (inferInstance : Algebra.FormallySmooth R A)
  exact P.exact_cotangentComplex_toKaehler.splitInjectiveEquiv
    P.toKaehler_surjective ⟨h.choose, h.choose_spec⟩

 def smoothPresentationCotangentEquiv :
    P.CotangentSpace ≃ₗ[A] P.Cotangent × KaehlerDifferential R A :=
  (smoothPresentationCotangentSplitting P).val

 theorem smoothPresentationCotangentEquiv_cotangent (x : P.Cotangent) :
    smoothPresentationCotangentEquiv P (P.cotangentComplex x) = (x, 0) := by
  have h := (smoothPresentationCotangentSplitting P).property.1
  exact (congrArg (smoothPresentationCotangentEquiv P) (LinearMap.congr_fun h x)).trans
    ((smoothPresentationCotangentEquiv P).apply_symm_apply (x, 0))

 theorem smoothPresentationCotangentEquiv_toKaehler (x : P.CotangentSpace) :
    P.toKaehler x = (smoothPresentationCotangentEquiv P x).2 :=
  LinearMap.congr_fun (smoothPresentationCotangentSplitting P).property.2 x

 theorem smoothPresentationCotangentEquiv_equation (x : P.ker) :
    smoothPresentationCotangentEquiv P (1 ⊗ₜ[P.Ring] KaehlerDifferential.D R P.Ring x.val) =
      (Algebra.Extension.Cotangent.mk x, 0) := by
  simpa only [Algebra.Extension.cotangentComplex_mk] using
    smoothPresentationCotangentEquiv_cotangent P (Algebra.Extension.Cotangent.mk x)

end ArithCoh.Archimedean
