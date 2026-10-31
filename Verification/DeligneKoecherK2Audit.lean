import RequestProject.Siegel.KoecherFaltingsModuli
import RequestProject.Siegel.KoecherLevelOne

/-! Audit, milestone K2 (rows N05, N06 complete). The second half re-declares the consumer's
definitions verbatim (rr/FaltingsIfaceModuli.lean, gifted-allen `2bd4baeb4`; `IsSiegel` from
RequestProject/Theta/Core/Theta.lean) in an audit-only namespace and checks that the proofs
inhabit `FaltingsModuliKoecherBounded g` and `FaltingsModuliUnitConstant g` by plain terms. -/

#print axioms ArithCoh.Faltings.Noether.faltingsModuliKoecherBounded_proof
#print axioms ArithCoh.Faltings.Noether.faltingsModuliUnitConstant_proof
#print axioms ArithCoh.Siegel.siegel_koecher_const
#print axioms ArithCoh.Siegel.siegel_curve_real
#print axioms ArithCoh.Siegel.siegel_curve_const
#print axioms ArithCoh.Siegel.koecher_base
#print axioms ArithCoh.Siegel.koecherHyp_of_multInv
#print axioms ArithCoh.Siegel.IsSiegelMultInv.periodic
#print axioms ArithCoh.Siegel.IsSiegelMultInv.of_norm
#print axioms ArithCoh.Siegel.siegel_ratio_const
#print axioms ArithCoh.Siegel.koecher_genusOne_const
#print axioms ArithCoh.Siegel.siegelG1_levelOne_const
#print axioms ArithCoh.Siegel.koecherFMSiegelAct_eq
#print axioms ArithCoh.Siegel.koecherFMGammaTwo_iff


namespace DeligneKoecherK2AuditTheta
def IsSiegel {ι : Type} [Fintype ι] (Ω : Matrix ι ι ℂ) : Prop := Ω.IsSymm ∧ (Ω.map Complex.im).PosDef
end DeligneKoecherK2AuditTheta

namespace DeligneKoecherK2AuditNoether
def faltingsModuliSiegelSpace (g : ℕ) : Set (Fin g → Fin g → ℂ) :=
  {Z | DeligneKoecherK2AuditTheta.IsSiegel (Matrix.of Z)}
def faltingsModuliGammaTwo (g : ℕ) : Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  {γ | γ ∈ Matrix.symplecticGroup (Fin g) ℤ ∧ γ.map (Int.castRingHom (ZMod 2)) = 1}
noncomputable def faltingsModuliSiegelAct {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Z : Fin g → Fin g → ℂ) : Fin g → Fin g → ℂ :=
  let γc := γ.map (Int.castRingHom ℂ)
  Matrix.of.symm ((γc.toBlocks₁₁ * Matrix.of Z + γc.toBlocks₁₂) *
    (γc.toBlocks₂₁ * Matrix.of Z + γc.toBlocks₂₂)⁻¹)
def FaltingsModuliKoecherBounded (g : ℕ) : Prop :=
  2 ≤ g → ∀ f : (Fin g → Fin g → ℂ) → ℂ,
    DifferentiableOn ℂ f (faltingsModuliSiegelSpace g) →
    (∀ γ ∈ faltingsModuliGammaTwo g, ∀ Z ∈ faltingsModuliSiegelSpace g,
      f (faltingsModuliSiegelAct γ Z) = f Z) →
    BddAbove ((fun Z => ‖f Z‖) ''
      {Z ∈ faltingsModuliSiegelSpace g | ((Matrix.of Z).map Complex.im - 1).PosSemidef})
def FaltingsModuliUnitConstant (g : ℕ) : Prop :=
  2 ≤ g → ∀ f : (Fin g → Fin g → ℂ) → ℂ,
    DifferentiableOn ℂ f (faltingsModuliSiegelSpace g) →
    (∀ Z ∈ faltingsModuliSiegelSpace g, f Z ≠ 0) →
    (∀ γ ∈ faltingsModuliGammaTwo g, ∀ Z ∈ faltingsModuliSiegelSpace g,
      ‖f (faltingsModuliSiegelAct γ Z)‖ = ‖f Z‖) →
    ∃ a : ℂ, ∀ Z ∈ faltingsModuliSiegelSpace g, f Z = a

example (g : ℕ) : FaltingsModuliKoecherBounded g :=
  ArithCoh.Faltings.Noether.faltingsModuliKoecherBounded_proof g
example (g : ℕ) : FaltingsModuliUnitConstant g :=
  ArithCoh.Faltings.Noether.faltingsModuliUnitConstant_proof g
end DeligneKoecherK2AuditNoether
