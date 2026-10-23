import GateAPointFixed
import GateAPointEval
import GateAPointSquare
import ActualOriginalThetaResidueConstruction
import ActualOriginalThetaQEvaluationAnalytic

/-!
# The marked residues lift to rational points of the doubled cover (Gate A, premise `H`)

On the ORIGINAL presentation (`nativeAffine = Genuine.orbifold E ℓ M false`, equality
`nativeAffine_eq`) and at the ORIGINAL constructed residue `originalPointResidue … j` of EVERY
label `j`, this module evaluates the chart functions of the doubled cover `Ÿ` of
`GateADoubleOriginal`:

* `nativeCoordinateEquiv_apply`, `nativeCoordinateEquiv_presXG`: the existing native coordinate
  equivalence is the cast along the presentation equality, and it sends the generic `x` of the
  presentation to the generic `x` (no new identification is introduced);
* `nativeToDivision_presXG`: the restriction to the division normalization sends it to `x(G)`;
* `divisionEvaluation_xGd`: the residue sends `x(G)` to `x(ℓ • P_j)` (`GateAPointEval`);
* `eval_presXG`: hence the native evaluation of the generic `x` is `x(μ₋)`, because
  `ℓ • P_j = μ₋` (`evaluationPoint_over_muMinus`);
* `eval_presF`: **the first chart function `x − e` evaluates to `X(−1) − X(√q)`** at every marked
  residue, with `X` the Tate coordinate of the ORIGINAL Tate parameter and `√q = z^ℓ`;
* `exists_chart_roots`: there are `a, b ∈ K_v` with `a² = f(P)`, `b² = g(P)`, `ab = y'(P)`, using
  `GateAPointSquare` and the existing square root `τ = fourthRootUnit` of `−1` in `K_v`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.GateAPointValue

open NumberField WeierstrassCurve Iut.Anabelian Iut.Anabelian.Genuine TemperedFundamentalGroups
open TateCurvesTheta Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualOriginalThetaQEvaluationPoints
open ActualInitialThetaGaussianPilot ActualOriginalThetaResidueLocal
open ActualOriginalThetaResidueConstruction
open GateATateModel GateAGraphCharacter GateADoubleOriginal GateAPointFixed
attribute [local instance low] Classical.propDecidable

/-! ### The native coordinate equivalence is a cast -/

theorem mpr_equiv_apply {k : Type u} [Field k] {Pt : Type v} (F : Pt → AffineOrbifold k)
    {N : Type u} [CommRing N] [Algebra k N] {P Q : Pt} (hPQ : P = Q)
    (hT : ((F P).R ≃ₐ[k] N) = ((F Q).R ≃ₐ[k] N)) (e : (F Q).R ≃ₐ[k] N) (x : (F P).R) :
    (hT.mpr e) x = e (cast (congrArg (fun P => (F P).R) hPQ) x) := by
  subst hPQ
  rfl

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

theorem nativeCoordinateEquiv_apply (x : (nativeAffine h27 D w).R) :
    nativeCoordinateEquiv h27 D w x =
      cast (congrArg (fun P => (Sigma.fst P : AffineOrbifold _).R)
        (Orbicurve.temperedPresentation_of_charZero (localCurve h27 D w))) x := by
  unfold nativeCoordinateEquiv
  exact mpr_equiv_apply Sigma.fst (Orbicurve.temperedPresentation_of_charZero _) _
    AlgEquiv.refl x

/-- **The native coordinate equivalence sends the generic `x` of the presentation to `x`.** -/
theorem nativeCoordinateEquiv_presXG :
    nativeCoordinateEquiv h27 D w (presXG (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (nativeAffine h27 D w) (nativeAffine_eq h27 D w)) =
    xR (localCurve h27 D w).E
      (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M)
      (xG_yG_mem_geomField (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M).1 := by
  rw [nativeCoordinateEquiv_apply, presXG_eq_cast]
  have key : ∀ (b : Bool), b = false → ∀ (T : Type)
      (h1 : (orbifold (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M false).R = T)
      (h2 : T = (orbifold (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M b).R)
      (a : (orbifold (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M false).R),
      cast h2 (cast h1 a) = a := by
    intro b hb T h1 h2 a
    subst hb
    subst h1
    rfl
  exact key _ (original_pm_false h27 D w) _ _ _ _

theorem nativeToDivision_eq_ringMap (r : (nativeAffine h27 D w).R) :
    nativeToDivision h27 D w r = AffOrbicurve.ringMap (xG (localCurve h27 D w).E)
      (geomField_le_QFieldX (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M) (nativeCoordinateEquiv h27 D w r) := rfl

theorem ringMap_xR :
    AffOrbicurve.ringMap (xG (localCurve h27 D w).E)
      (geomField_le_QFieldX (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M) (xR (localCurve h27 D w).E
      (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M)
      (xG_yG_mem_geomField (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M).1) = (show DivisionRing h27 D w from
      GateAPointEval.xGd (localCurve h27 D w).E (localCurve h27 D w).level) := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- **Restriction to the division normalization sends the generic `x` to `x(G)`.** -/
theorem nativeToDivision_presXG :
    nativeToDivision h27 D w (presXG (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (nativeAffine h27 D w) (nativeAffine_eq h27 D w)) =
    (show DivisionRing h27 D w from
      GateAPointEval.xGd (localCurve h27 D w).E (localCurve h27 D w).level) :=
  (nativeToDivision_eq_ringMap h27 D w _).trans
    ((congrArg _ (nativeCoordinateEquiv_presXG h27 D w)).trans (ringMap_xR h27 D w))

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

/-- **The residue sends `x(G)` to `x(ℓ • P_j)`.** -/
theorem divisionEvaluation_xGd (S : OriginalPointResidue h27 D w htwo hw z j) :
    divisionEvaluation h27 D w htwo hw z j S
        (GateAPointEval.xGd (localCurve h27 D w).E (localCurve h27 D w).level) =
      ptX (D.ℓ • evaluationPoint h27 D htwo w hw z j) := by
  have hne := ell_smul_evaluationPoint_ne_zero h27 D w htwo hw z j
  obtain ⟨x, y, h, hP⟩ : ∃ (x y : K h27 D w) (h : (localCurve h27 D w).E.toAffine.Nonsingular x y),
      evaluationPoint h27 D htwo w hw z j = Affine.Point.some x y h := by
    cases he : evaluationPoint h27 D htwo w hw z j with
    | zero => exact (hne (by rw [he]; exact nsmul_zero _)).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hS : ∀ c : K h27 D w, divisionEvaluation h27 D w htwo hw z j S
      (algebraMap (K h27 D w) (GateAPointEval.DivR (localCurve h27 D w).E
        (localCurve h27 D w).level) c) = c := fun c => S.1.2.2 c
  -- the division coordinate specializes to `x`
  have hX : divisionEvaluation h27 D w htwo hw z j S
      (GateAPointEval.dX (localCurve h27 D w).E (localCurve h27 D w).level) = x := by
    obtain ⟨⟨f₁, f₂⟩, hf₂, hrel, hval⟩ := S.2.1
    have hmul : GateAPointEval.dX (localCurve h27 D w).E (localCurve h27 D w).level *
        (show GateAPointEval.DivR (localCurve h27 D w).E (localCurve h27 D w).level from f₂) =
        (show GateAPointEval.DivR (localCurve h27 D w).E (localCurve h27 D w).level from f₁) := by
      apply CoordRing.algebraMap_injective
      rw [map_mul]
      exact congrArg Subtype.val hrel
    have h1 := congrArg (divisionEvaluation h27 D w htwo hw z j S) hmul
    rw [map_mul] at h1
    change _ * S.1.2.1 (Ideal.Quotient.mk S.1.1 f₂) = S.1.2.1 (Ideal.Quotient.mk S.1.1 f₁) at h1
    rw [hval] at h1
    have hx : pointX h27 D w htwo hw z j = x := by
      simp only [pointX, hP]
      rfl
    rw [← hx]
    exact mul_right_cancel₀ hf₂ h1
  have hN : Genuine.effLevel (localCurve h27 D w).level •
      (Affine.Point.some x y h : (localCurve h27 D w).E.toAffine.Point) ≠ 0 := by
    rw [effLevel_local_level h27 D w hw, ← hP]
    exact hne
  have := GateAPointEval.eval_xGd (localCurve h27 D w).E (localCurve h27 D w).level
    (divisionEvaluation h27 D w htwo hw z j S) hS h hX hN
  rw [effLevel_local_level h27 D w hw, ← hP] at this
  exact this

/-- **The native evaluation of the generic `x` at every marked residue is `x(μ₋)`.** -/
theorem eval_presXG :
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).1
        (presXG (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
          (nativeAffine h27 D w) (nativeAffine_eq h27 D w)) =
      ptX (muMinus h27 D w hw) := by
  rw [nativeEvaluation_restricts, nativeToDivision_presXG, divisionEvaluation_xGd,
    evaluationPoint_over_muMinus h27 D htwo w hw (D.V.isBadPlace_sectFin hw)]

/-! ### The value of the first chart function -/

/-- `−1` is not in `q^ℤ` for the ORIGINAL Tate parameter. -/
theorem neg_one_not_mem_zpowers : ∀ n : ℤ,
    ((tateParam h27 D w hw).q : K h27 D w) ^ n * ((-1 : (K h27 D w)ˣ) : K h27 D w) ≠ 1 := by
  intro n hn
  have hnNorm := congrArg (fun x : K h27 D w => ‖x‖) hn
  simp only [Units.val_neg, Units.val_one, norm_mul, norm_neg, norm_one, mul_one,
    norm_zpow] at hnNorm
  have hpow := (zpow_right_injective₀ (localTate h27 D w hw).norm_q_pos
    (localTate h27 D w hw).norm_q_lt_one.ne) (hnNorm.trans (zpow_zero _).symm)
  have hn0 : n = 0 := hpow
  rw [hn0, zpow_zero, one_mul] at hn
  have hn' : (-1 : K h27 D w) = 1 := by simpa using hn
  have h2 : (2 : K h27 D w) = 0 := by linear_combination (-1 : K h27 D w) * hn'
  have := norm_two h27 D w (D.V.isBadPlace_sectFin hw)
  rw [h2, norm_zero] at this
  exact zero_ne_one this

/-- **`μ₋` has Tate coordinate `X(−1)`** in the ORIGINAL model `C • E`. -/
theorem muMinus_tateX :
    (((modelChange h27 D w hw).u⁻¹ : (K h27 D w)ˣ) : K h27 D w) ^ 2 *
        (ptX (muMinus h27 D w hw) - (modelChange h27 D w hw).r) =
      (tateParam h27 D w hw).X (-1) := by
  obtain ⟨x, y, h, hP⟩ := muMinus_some h27 D w hw
  have hx := (localTate h27 D w hw).iso_x (-1) (neg_one_not_mem_zpowers h27 D w hw)
  change Iut.xCoord (modelChange h27 D w hw) (muMinus h27 D w hw) = _ at hx
  rw [hP] at hx ⊢
  change (x - (modelChange h27 D w hw).r) / ((modelChange h27 D w hw).u : K h27 D w) ^ 2 = _ at hx
  rw [← hx, Units.val_inv_eq_inv_val, inv_pow, div_eq_inv_mul]
  rfl

/-- **The first chart function `f = x − e` evaluates to `X(−1) − X(√q)`** at every marked residue. -/
theorem eval_presF :
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).1
        (presF (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
          (originalTateForm h27 D htwo w hw z) _ _
          (GateADoubleOriginal.twoTorsion_equation h27 D htwo w hw z)
          (GateADoubleOriginal.twoTorsion_neg h27 D htwo w hw z)
          (nativeAffine h27 D w) (nativeAffine_eq h27 D w)) =
      (tateParam h27 D w hw).X (-1) -
        (tateParam h27 D w hw).X (GateADoubleOriginal.rootParam h27 D htwo w hw z).q := by
  rw [presF_eq, map_sub, map_mul, map_pow, map_sub, eval_presXG]
  have hc : ∀ c : K h27 D w,
      (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).1
        (algebraMap (K h27 D w) (nativeAffine h27 D w).R c) = c :=
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).2
  rw [hc, hc, hc, originalTateForm_C, muMinus_tateX]

/-- If `a² = F ≠ 0` and `Y² = F G`, then `b = Y/a` has `b² = G` and `ab = Y`. -/
theorem cofactor_root {k : Type*} [Field k] {F G Y a : k} (ha : a ^ 2 = F) (hF : F ≠ 0)
    (hrel : Y ^ 2 = F * G) : ∃ b : k, b ^ 2 = G ∧ a * b = Y := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hF (by rw [← ha]; ring)
  refine ⟨Y / a, ?_, by field_simp⟩
  rw [div_pow, hrel, ← ha]
  field_simp

/-- `√q` squares to the ORIGINAL Tate parameter, as elements of `K_v`. -/
theorem rootParam_sq_val :
    ((GateADoubleOriginal.rootParam h27 D htwo w hw z).q : K h27 D w) ^ 2 =
      ((tateParam h27 D w hw).q : K h27 D w) := by
  rw [← Units.val_pow_eq_pow_val, GateADoubleOriginal.rootParam_sq]

/-- **The chart functions of the doubled cover have rational square roots at every marked
residue**: `a² = f(P)`, `b² = g(P)`, `ab = y'(P)` with `a, b ∈ K_v`. Uses `τ = fourthRootUnit`
(`τ² = −1`) and `‖2‖ = 1` of the ORIGINAL completion. -/
theorem exists_chart_roots :
    ∃ a b : K h27 D w,
      a ^ 2 = (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).1
        (presF (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
          (originalTateForm h27 D htwo w hw z) _ _
          (GateADoubleOriginal.twoTorsion_equation h27 D htwo w hw z)
          (GateADoubleOriginal.twoTorsion_neg h27 D htwo w hw z)
          (nativeAffine h27 D w) (nativeAffine_eq h27 D w)) ∧
      b ^ 2 = (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).1
        (presG (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
          (originalTateForm h27 D htwo w hw z) _ _
          (GateADoubleOriginal.twoTorsion_equation h27 D htwo w hw z)
          (GateADoubleOriginal.twoTorsion_neg h27 D htwo w hw z)
          (nativeAffine h27 D w) (nativeAffine_eq h27 D w)) ∧
      a * b = (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).1
        (presYY (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
          (originalTateForm h27 D htwo w hw z) _ _
          (GateADoubleOriginal.twoTorsion_equation h27 D htwo w hw z)
          (GateADoubleOriginal.twoTorsion_neg h27 D htwo w hw z)
          (nativeAffine h27 D w) (nativeAffine_eq h27 D w)) := by
  have h2 := norm_two h27 D w (D.V.isBadPlace_sectFin hw)
  have hτ : ((ActualOriginalThetaQEvaluationAnalytic.fourthRootUnit h27 D w : (K h27 D w)ˣ) :
      K h27 D w) ^ 2 = -1 := by
    rw [← Units.val_pow_eq_pow_val, ActualOriginalThetaQEvaluationAnalytic.fourthRootUnit_sq]
    simp
  obtain ⟨a, ha⟩ := GateAPointSquare.exists_sq_X_neg_one_sub (tateParam h27 D w hw) h2 _ hτ
    _ (rootParam_sq_val h27 D w htwo hw z)
  have hne := GateAPointSquare.X_neg_one_sub_ne_zero (tateParam h27 D w hw) h2
    _ (rootParam_sq_val h27 D w htwo hw z)
  rw [← eval_presF h27 D w htwo hw z j] at ha hne
  have hrel := congrArg
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).1
    (presYY_sq (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
      (originalTateForm h27 D htwo w hw z) _ _
      (GateADoubleOriginal.twoTorsion_equation h27 D htwo w hw z)
      (GateADoubleOriginal.twoTorsion_neg h27 D htwo w hw z)
      (nativeAffine h27 D w) (nativeAffine_eq h27 D w))
  rw [map_pow, map_mul] at hrel
  obtain ⟨b, hb, hab⟩ := cofactor_root ha hne hrel
  exact ⟨a, b, ha, hb, hab⟩

end Iut.SourceFaithful.GateAPointValue

#print axioms Iut.SourceFaithful.GateAPointValue.eval_presXG
#print axioms Iut.SourceFaithful.GateAPointValue.eval_presF
#print axioms Iut.SourceFaithful.GateAPointValue.exists_chart_roots
