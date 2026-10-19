import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionCore
noncomputable section
open scoped TensorProduct
open ArithCoh.DRR.InsertionMaps
namespace ArithCoh.Archimedean.ComplexPointInsertion
section FiniteImageTransitivity
variable {A₀ B₀ N₀ Q₁ Q₂ QT A₁ B₁ N₁ : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
  [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
  [AddCommGroup N₀] [Module ℂ N₀] [FiniteDimensional ℂ N₀]
  [AddCommGroup Q₁] [Module ℂ Q₁] [FiniteDimensional ℂ Q₁]
  [AddCommGroup Q₂] [Module ℂ Q₂] [FiniteDimensional ℂ Q₂]
  [AddCommGroup QT] [Module ℂ QT] [FiniteDimensional ℂ QT]
  [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]
  [AddCommGroup N₁] [Module ℂ N₁] [FiniteDimensional ℂ N₁]

theorem finiteImageInsertion_transitivity_total_maps
    (fT : A₀ →ₗ[ℂ] N₀) (hT : A₁ →ₗ[ℂ] N₁)
    (E : ExactRow ℂ Q₁ QT Q₂) (f : A₀ →ₗ[ℂ] B₀) (i : B₀ →ₗ[ℂ] N₀)
    (q₁ : B₀ →ₗ[ℂ] Q₁) (q₂ : N₀ →ₗ[ℂ] Q₂) (qT : N₀ →ₗ[ℂ] QT)
    (δ₁ : Q₁ →ₗ[ℂ] A₁) (δ₂ : Q₂ →ₗ[ℂ] B₁) (δT : QT →ₗ[ℂ] A₁)
    (h : A₁ →ₗ[ℂ] B₁) (g : B₁ →ₗ[ℂ] N₁)
    (hf : Function.Injective f) (hi : Function.Injective i)
    (hfq₁ : Function.Exact f q₁) (hiq₂ : Function.Exact i q₂)
    (hfiqT : Function.Exact fT qT)
    (hex₁ : Function.Exact q₁ δ₁) (hex₂ : Function.Exact q₂ δ₂)
    (hexT : Function.Exact qT δT)
    (hexH : Function.Exact δ₁ h) (hexG : Function.Exact δ₂ g)
    (hexHT : Function.Exact δT hT)
    (hh : Function.Surjective h) (hg : Function.Surjective g)
    (hmid : qT ∘ₗ i = E.i ∘ₗ q₁) (hquot : E.q ∘ₗ qT = q₂)
    (hfirst : δT ∘ₗ E.i = δ₁) (hsecond : h ∘ₗ δT = δ₂ ∘ₗ E.q)
    (efT : fT = i ∘ₗ f) (ehT : hT = g ∘ₗ h)
    (hfT : Function.Injective fT) (hhT : Function.Surjective hT)
    (z : CohomologyLine A₀ A₁) (u : TopExterior Q₁) (v : TopExterior Q₂) :
    imageFiveTermInsertion fT qT δT hT
      hfT hfiqT hexT hexHT hhT
      (z ⊗ₜ[ℂ] rowExterior E (u ⊗ₜ[ℂ] v)) =
      (-1 : ℂ) ^ (Module.finrank ℂ (LinearMap.range δ₁) *
        Module.finrank ℂ (LinearMap.range q₂)) •
        imageFiveTermInsertion i q₂ δ₂ g hi hiq₂ hex₂ hexG hg
          (imageFiveTermInsertion f q₁ δ₁ h hf hfq₁ hex₁ hexH hh
            (z ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) := by
  subst fT
  subst hT
  exact finiteImageInsertion_transitivity E f i q₁ q₂ qT δ₁ δ₂ δT h g
    hf hi hfq₁ hiq₂ hfiqT hex₁ hex₂ hexT hexH hexG hexHT hh hg
    hmid hquot hfirst hsecond z u v
end FiniteImageTransitivity
end ArithCoh.Archimedean.ComplexPointInsertion
