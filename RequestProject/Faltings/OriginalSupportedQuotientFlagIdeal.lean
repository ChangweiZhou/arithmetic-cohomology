import RequestProject.Faltings.OriginalSupportedQuotientCoordinateFlag

/-! The rank-one image in the actual supported-H0 coordinate flag is nonzero.
The witness is a cleared denominator of the SAME retained bQ vector. Neither
a principal ideal nor a separate frame is substituted for the actual image.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open scoped TensorProduct nonZeroDivisors Classical
local macro "flagIdealActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- Clearing one retained coordinate vector gives an actual integral section. -/
theorem originalQuotientCoordinate_denominator
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    ∃ (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) (a : (𝓞 K)⁰),
      ∀ j : Fin (originalSupportedQDetData C E N hN).rank,
        originalQuotientCoordinate C E N hN j x =
          (a : 𝓞 K) • (Finsupp.single i (1 : K)) j := by
  let g := TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) (restrictQuot E.ι N) 0) 1
  let b := (originalSupportedQDetData C E N hN).basis
  obtain ⟨z, hz⟩ := IsLocalizedModule.surj (𝓞 K)⁰ g (b i)
  refine ⟨z.1, z.2, ?_⟩
  intro j
  have h := congrArg (fun v => b.repr v j) hz
  change b.repr ((1 : K) ⊗ₜ[𝓞 K] z.1) j = _
  calc
    _ = b.repr (((z.2 : (𝓞 K)⁰) : 𝓞 K) • b i) j := by
      simpa only [g, Submonoid.smul_def] using h.symm
    _ = (((z.2 : (𝓞 K)⁰) : 𝓞 K) • b.repr (b i)) j :=
      congrArg (fun v => v j)
        ((b.repr.toLinearMap.restrictScalars (𝓞 K)).map_smul (z.2 : 𝓞 K) (b i))
    _ = _ := by rw [Basis.repr_self, Finsupp.smul_apply]

/-- The last-coordinate ideal in this actual adjacent row cannot vanish. -/
theorem originalQuotientFlagIdeal_ne_bot
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    originalQuotientFlagIdeal C E N hN i ≠ ⊥ := by
  obtain ⟨x, a, hx⟩ := originalQuotientCoordinate_denominator C E N hN i
  have hflag : x ∈ originalQuotientCoordinateFlag C E N hN (i.val + 1) := by
    intro j hj
    have hij : i ≠ j := by
      intro he
      subst j
      omega
    rw [hx j]
    simp only [Finsupp.single_apply, if_neg hij, smul_zero]
  have hi : originalQuotientCoordinate C E N hN i x = algebraMap (𝓞 K) K (a : 𝓞 K) := by
    rw [hx i]
    simp only [Finsupp.single_eq_same, Algebra.smul_def, mul_one]
  have hmem : originalQuotientCoordinate C E N hN i x ∈
      originalQuotientFlagIdeal C E N hN i := ⟨⟨x, hflag⟩, rfl⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2 (hi.symm.trans hmem)

/-- The exact coordinate image is an invertible fractional ideal. -/
theorem originalQuotientFlagIdeal_isUnit
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    IsUnit (originalQuotientFlagIdeal C E N hN i) := by
  letI := (flagIdealActual% actualMiddleQ_finite) C E N hN
  letI : Module.Finite (𝓞 K) (originalQuotientFlagIdeal C E N hN i) := by
    change Module.Finite (𝓞 K) (LinearMap.range _)
    exact Module.Finite.range _
  exact isUnit_of_fg_ne_bot _ (Module.Finite.iff_fg.mp inferInstance)
    (originalQuotientFlagIdeal_ne_bot C E N hN i)

#print axioms originalQuotientCoordinate_denominator
#print axioms originalQuotientFlagIdeal_ne_bot
#print axioms originalQuotientFlagIdeal_isUnit
end ArithCoh.Faltings.RiemannRochConstruction
