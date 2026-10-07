module

public import RequestProject.SerreLambda.P1SerreGeometricSetup
public import RequestProject.SerreLambda.LineInversePairing

/-! The actual P¹ Serre target is the complementary twist. The inverse-line
comparison is built by genuine section multiplication and original-frame
evaluation, independently of every trace or Serre comparison map. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom

namespace ArithCoh.SerreLambda

section Twists
variable (R : Type) [CommRing R]

/-- Actual tensor multiplication on the two standard projective charts. -/
def p1ProjectiveTwistTensorIso (n m k : ℤ) (hk : n + m = k) :
    sheafTensor (PNTwist R 1 n) (PNTwist R 1 m) ≅ PNTwist R 1 k :=
  chartTensorIso (coordinatePowerCocycle_add_eq R 1 hk) (standardOpen_covers R 1)

theorem p1TwistZeroInverse_coordinates (i : Fin 2) (W : (space R 1).Opens)
    (hW : W ≤ standardOpen R 1 i) (r : Γ(space R 1, W)) :
    twistChartSections R 1 0 i hW ((PNTwist_zero_iso R 1).inv.app W r) = r := by
  change resO (le_inf le_rfl hW) (resO inf_le_left r) = r
  rw [resO_resO, resO_refl]

theorem p1TwistZero_coordinates (i : Fin 2) (W : (space R 1).Opens)
    (hW : W ≤ standardOpen R 1 i) (s : Γ(PNTwist R 1 0, W)) :
    (PNTwist_zero_iso R 1).hom.app W s = twistChartSections R 1 0 i hW s := by
  have hs : (PNTwist_zero_iso R 1).inv.app W
      ((PNTwist_zero_iso R 1).hom.app W s) = s := by
    exact congrArg (fun f : PNTwist R 1 0 ⟶ PNTwist R 1 0 => f.app W s)
      (PNTwist_zero_iso R 1).hom_inv_id
  have h := congrArg (twistChartSections R 1 0 i hW) hs
  rw [p1TwistZeroInverse_coordinates] at h
  exact h

/-- Evaluation `O(n) × O(-n) → O`, from actual multiplication and the
standard-coordinate unit trivialization of `O(0)`. -/
def p1TwistSectionPairing (n : ℤ) :
    LineSectionPairing (PNTwist R 1 n) (PNTwist R 1 (-n)) where
  app W := LinearMap.mk₂ _
    (fun s t => (PNTwist_zero_iso R 1).hom.app W
      (PNTwist_mul R 1 (add_neg_cancel n) W s t))
    (fun s s' t => by simp only [map_add, LinearMap.add_apply])
    (fun r s t => by
      simp only [map_smul, LinearMap.smul_apply, Scheme.Modules.Hom.app_smul])
    (fun s t t' => by simp only [map_add])
    (fun r s t => by simp only [map_smul, Scheme.Modules.Hom.app_smul])
  res W W' h s t := by
    change resO h ((PNTwist_zero_iso R 1).hom.app W
      (PNTwist_mul R 1 (add_neg_cancel n) W s t)) =
      (PNTwist_zero_iso R 1).hom.app W'
        (PNTwist_mul R 1 (add_neg_cancel n) W' (moduleRes _ h s) (moduleRes _ h t))
    rw [← PNTwist_mul_res]
    exact (ConcreteCategory.congr_hom
      ((PNTwist_zero_iso R 1).hom.mapPresheaf.naturality (homOfLE h).op)
      (PNTwist_mul R 1 (add_neg_cancel n) W s t)).symm

/-- The pairing is precisely multiplication in each original twist frame. -/
theorem p1TwistSectionPairing_coordinates (n : ℤ) (i : Fin 2)
    (W : (space R 1).Opens) (hW : W ≤ standardOpen R 1 i)
    (s : Γ(PNTwist R 1 n, W)) (t : Γ(PNTwist R 1 (-n), W)) :
    (p1TwistSectionPairing R n).app W s t =
      twistChartSections R 1 n i hW s * twistChartSections R 1 (-n) i hW t := by
  change (PNTwist_zero_iso R 1).hom.app W _ = _
  rw [p1TwistZero_coordinates R i W hW, twistChartSections_mul]

variable (n : ℤ) (hL : LocallyRankOne (PNTwist R 1 n))

/-- Restrict the original chosen line frames to the genuine standard charts. -/
def p1InversePairingCover (a : space R 1 × Fin 2) : (space R 1).Opens :=
  lineInverseCover (PNTwist R 1 n) hL a.1 ⊓ standardOpen R 1 a.2

theorem p1InversePairingCover_covers :
    (⨆ a, p1InversePairingCover R n hL a) = ⊤ := by
  apply top_unique
  intro x hx
  have hx' : x ∈ ⨆ i, standardOpen R 1 i := by
    rw [standardOpen_covers]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  exact Opens.mem_iSup.mpr ⟨(x, i), (hL x).choose_spec.1, hi⟩

/-- Contraction with every original positive generator is an isomorphism
on the refined charts. Its scalar is proved using the positive frame change. -/
theorem p1TwistSectionPairing_generator_bijective
    (a : space R 1 × Fin 2) (W : (space R 1).Opens)
    (hW : W ≤ p1InversePairingCover R n hL a) :
    Function.Bijective ((p1TwistSectionPairing R n).app W
      (inversePairingGenerator (lineInverseCover (PNTwist R 1 n) hL)
        (lineInverseOriginalCoordinates (PNTwist R 1 n) hL) a.1 W
        (hW.trans inf_le_left))) := by
  let A := lineInverseOriginalCoordinates (PNTwist R 1 n) hL a.1
  let cp := twistChartSections R 1 n a.2 (hW.trans inf_le_right)
  let cq := twistChartSections R 1 (-n) a.2 (hW.trans inf_le_right)
  let f := (A.e W (hW.trans inf_le_left)).symm.trans cp
  let e := cq.trans f
  have he : (p1TwistSectionPairing R n).app W
      (inversePairingGenerator (lineInverseCover (PNTwist R 1 n) hL)
        (lineInverseOriginalCoordinates (PNTwist R 1 n) hL) a.1 W
        (hW.trans inf_le_left)) = e.toLinearMap := by
    ext q
    rw [p1TwistSectionPairing_coordinates R n a.2 W (hW.trans inf_le_right)]
    change f 1 * cq q = f (cq q)
    have hf : f (cq q) = cq q * f 1 := by
      simpa only [smul_eq_mul, mul_one] using f.map_smul (cq q) 1
    exact (mul_comm _ _).trans hf.symm
  rw [he]
  exact e.bijective

/-- The complementary twist is the actual chosen inverse line, with its
comparison constructed directly from section evaluation. -/
def p1TwistInverseIso : PNTwist R 1 (-n) ≅ lineInverse (PNTwist R 1 n) hL := by
  haveI := pairingToInverseHom_isIso (p1TwistSectionPairing R n)
    (lineInverseCover (PNTwist R 1 n) hL)
    (lineInverseOriginalCoordinates (PNTwist R 1 n) hL)
    (p1InversePairingCover R n hL) (p1InversePairingCover_covers R n hL)
    Prod.fst (fun _ => inf_le_left) (p1TwistSectionPairing_generator_bijective R n hL)
  exact asIso (pairingToInverseHom (p1TwistSectionPairing R n)
    (lineInverseCover (PNTwist R 1 n) hL)
    (lineInverseOriginalCoordinates (PNTwist R 1 n) hL))

end Twists

section Arithmetic
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- The independently defined actual arithmetic Serre target on P¹ is the
complementary twist. No trace map or desired determinant map is used. -/
def p1SerreTargetTwistIso :
    arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL ≅
      PNTwist (𝓞 K) 1 (-n - 2) :=
  sheafTensorIso
    (p1SerreOmegaAdjIso K ≪≫ (PNTwist_p1_iso (𝓞 K) (-2)).symm)
    (p1TwistInverseIso (𝓞 K) n hL).symm ≪≫
      p1ProjectiveTwistTensorIso (𝓞 K) (-2) (-n) (-n - 2) (by omega)

end Arithmetic

end ArithCoh.SerreLambda
