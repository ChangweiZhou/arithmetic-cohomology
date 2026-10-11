import Mathlib.RingTheory.LocalRing.Module

/-! Nakayama/flatness lifts a genuinely supplied special-fibre basis.
The pushforward module and its base-change identification must be constructed. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
variable {R M : Type*} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]

/-- Actual basis on the original module, using the reduction basis rather
than assuming the desired integral basis. -/
def liftedBasis {ι : Type*} (v : ι → M)
    (b : Module.Basis ι (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M))
    (hb : ∀ i,1 ⊗ₜ[R] v i=b i) : Module.Basis ι R M :=
  Module.Basis.mk
    (Module.IsLocalRing.linearIndependent_of_flat v (by
      have he : TensorProduct.mk R (IsLocalRing.ResidueField R) M 1 ∘ v=b := funext hb
      rw [he]
      exact b.linearIndependent))
    (IsLocalRing.span_eq_top_of_tmul_eq_basis v b hb).ge

@[simp] lemma liftedBasis_apply {ι : Type*} (v : ι → M)
    (b : Module.Basis ι (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M))
    (hb : ∀ i,1 ⊗ₜ[R] v i=b i) (i : ι) : liftedBasis v b hb i=v i := by
  simp [liftedBasis]
end ArithCoh.Parshin.PicardTheoremBFromStableModel
