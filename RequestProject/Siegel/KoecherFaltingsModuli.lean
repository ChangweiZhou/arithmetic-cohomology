import RequestProject.Siegel.KoecherMain

/-! # Rows N05 and N06 in the consumer's exact form

Consumer: `rr/FaltingsIfaceModuli.lean` on `claude/gifted-allen-66nogn` (commit `2bd4baeb4`),
`FaltingsModuliKoecherBounded g` (N05) and `FaltingsModuliUnitConstant g` (N06).
That file is not on this branch; its three definitions are copied verbatim here
(`koecherFMSiegelSpace`, `koecherFMGammaTwo`, `koecherFMSiegelAct`; `IsSiegel` unfolded to
`Ω.IsSymm ∧ (Ω.map im).PosDef`), so that `FaltingsModuliKoecherBounded g` is
`faltingsModuliKoecherBounded_proof g` and `FaltingsModuliUnitConstant g` is
`faltingsModuliUnitConstant_proof g` after `unfold`ing both sides.
Bridges: `koecherFMSiegelSpace_eq` (`rfl` with `siegelSpace`), `koecherFMSiegelAct_eq`,
`koecherFMGammaTwo_iff` (`= siegelGamma g 2`).
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- Consumer copy of `faltingsModuliSiegelSpace` (rr/FaltingsIfaceModuli.lean, gifted-allen
`2bd4baeb4`): `{Z | IsSiegel (Matrix.of Z)}` with `IsSiegel Ω := Ω.IsSymm ∧ (Ω.map im).PosDef`. -/
def koecherFMSiegelSpace (g : ℕ) : Set (Fin g → Fin g → ℂ) :=
  {Z | (Matrix.of Z).IsSymm ∧ ((Matrix.of Z).map Complex.im).PosDef}

/-- Consumer copy of `faltingsModuliGammaTwo`. -/
def koecherFMGammaTwo (g : ℕ) : Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  {γ | γ ∈ Matrix.symplecticGroup (Fin g) ℤ ∧ γ.map (Int.castRingHom (ZMod 2)) = 1}

/-- Consumer copy of `faltingsModuliSiegelAct`. -/
def koecherFMSiegelAct (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Z : Fin g → Fin g → ℂ) : Fin g → Fin g → ℂ :=
  let γc := γ.map (Int.castRingHom ℂ)
  Matrix.of.symm ((γc.toBlocks₁₁ * Matrix.of Z + γc.toBlocks₁₂) *
    (γc.toBlocks₂₁ * Matrix.of Z + γc.toBlocks₂₂)⁻¹)

theorem koecherFMSiegelSpace_eq : koecherFMSiegelSpace g = (siegelSpace g : Set _) := rfl

theorem koecherFMSiegelAct_eq (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Z : Fin g → Fin g → ℂ) : koecherFMSiegelAct γ Z = siegelAct (siegelIntCast γ) Z := by
  simp only [koecherFMSiegelAct, siegelAct, siegelNum, siegelDen, siegelIntCast,
    RingHom.mapMatrix_apply]
  have b11 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₁ =
      siegelCast ((γ.map (Int.castRingHom ℝ)).toBlocks₁₁) := by ext; simp [toBlocks₁₁]
  have b12 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₂ =
      siegelCast ((γ.map (Int.castRingHom ℝ)).toBlocks₁₂) := by ext; simp [toBlocks₁₂]
  have b21 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₁ =
      siegelCast ((γ.map (Int.castRingHom ℝ)).toBlocks₂₁) := by ext; simp [toBlocks₂₁]
  have b22 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₂ =
      siegelCast ((γ.map (Int.castRingHom ℝ)).toBlocks₂₂) := by ext; simp [toBlocks₂₂]
  rw [b11, b12, b21, b22]
  rfl

theorem koecherFMGammaTwo_iff (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    γ ∈ koecherFMGammaTwo g ↔ γ ∈ siegelGamma g 2 := by
  have key : γ.map (Int.castRingHom (ZMod 2)) = 1 ↔
      ∀ i j, ((2 : ℕ) : ℤ) ∣ γ i j - (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) i j := by
    constructor
    · intro h i j
      have := congrFun (congrFun h i) j
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      by_cases hij : i = j
      · subst hij; simpa [Matrix.one_apply] using this.symm
      · simpa [Matrix.one_apply, hij] using this.symm
    · intro h; ext i j
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mpr (h i j)
      by_cases hij : i = j
      · subst hij; simpa [Matrix.one_apply] using this.symm
      · simpa [Matrix.one_apply, hij] using this.symm
  exact and_congr Iff.rfl key


end ArithCoh.Siegel

namespace ArithCoh.Faltings.Noether

open ArithCoh.Siegel

/-- **N05, consumed form** (`FaltingsModuliKoecherBounded g`, rr/FaltingsIfaceModuli.lean on
gifted-allen `2bd4baeb4`, with `faltingsModuliSiegelSpace`, `faltingsModuliGammaTwo`,
`faltingsModuliSiegelAct` replaced by their verbatim copies `koecherFMSiegelSpace`,
`koecherFMGammaTwo`, `koecherFMSiegelAct`). Proof: Koecher constancy
(`siegel_koecher_const`); a constant is bounded. -/
theorem faltingsModuliKoecherBounded_proof (g : ℕ) :
    2 ≤ g → ∀ f : (Fin g → Fin g → ℂ) → ℂ,
      DifferentiableOn ℂ f (koecherFMSiegelSpace g) →
      (∀ γ ∈ koecherFMGammaTwo g, ∀ Z ∈ koecherFMSiegelSpace g,
        f (koecherFMSiegelAct γ Z) = f Z) →
      BddAbove ((fun Z => ‖f Z‖) ''
        {Z ∈ koecherFMSiegelSpace g | ((Matrix.of Z).map Complex.im - 1).PosSemidef}) := by
  intro hg f hf hinv
  have hm : IsSiegelMultInv 2 f := IsSiegelMultInv.of_inv fun M hM Z hZ => by
    rw [← koecherFMSiegelAct_eq]; exact hinv M ((koecherFMGammaTwo_iff M).mpr hM) Z hZ
  have hc := siegel_koecher_const hg two_pos hf hm
  refine ⟨‖f (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))‖, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩
  exact le_of_eq (by simp only; rw [hc Z hZ.1])

/-- **N06, consumed form** (`FaltingsModuliUnitConstant g`, same file and substitutions): a
nowhere-zero holomorphic function on `H_g` (`g ≥ 2`) whose modulus is `Γ(2)`-invariant is
constant. Proof: `‖f ∘ γ‖ = ‖f‖` with `f` zero-free gives `f ∘ γ = c_γ f`, `‖c_γ‖ = 1`
(`siegel_ratio_const`); then Koecher constancy with multipliers. -/
theorem faltingsModuliUnitConstant_proof (g : ℕ) :
    2 ≤ g → ∀ f : (Fin g → Fin g → ℂ) → ℂ,
      DifferentiableOn ℂ f (koecherFMSiegelSpace g) →
      (∀ Z ∈ koecherFMSiegelSpace g, f Z ≠ 0) →
      (∀ γ ∈ koecherFMGammaTwo g, ∀ Z ∈ koecherFMSiegelSpace g,
        ‖f (koecherFMSiegelAct γ Z)‖ = ‖f Z‖) →
      ∃ a : ℂ, ∀ Z ∈ koecherFMSiegelSpace g, f Z = a := by
  intro hg f hf hne hn
  have hm : IsSiegelMultInv 2 f := IsSiegelMultInv.of_norm hf hne fun M hM Z hZ => by
    rw [← koecherFMSiegelAct_eq]; exact hn M ((koecherFMGammaTwo_iff M).mpr hM) Z hZ
  exact ⟨_, siegel_koecher_const hg two_pos hf hm⟩

end ArithCoh.Faltings.Noether
