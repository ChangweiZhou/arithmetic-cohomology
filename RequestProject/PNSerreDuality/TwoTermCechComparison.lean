module

public import RequestProject.PNSerreDuality.TwoTermTraceRegression
public import RequestProject.PNSerreDuality.TwistCechLaurentComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! The literal mapping-cone realization of the two-column trace regression. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ} {a b : ℤ}
  (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N)

lemma twoTermTotal_outside (k j : ℤ) (l : ℕ) (x : (twistHomTwoTermTotal f hN).X k)
    (h : ¬ ((j = -1 ∨ j = 0) ∧ l = 0)) : x.1 j l = 0 := by
  apply (x.2 j l).2
  change ¬ l < (if j = -1 ∨ j = 0 then 1 else 0)
  split_ifs with hj
  · intro hl
    apply h
    exact ⟨hj, by omega⟩
  · simp

/-- The two supported columns, with their actual Cech degrees. -/
def twoTermTotalCoordinates (k : ℤ) :
    (twistHomTwoTermTotal f hN).X k ≃ₗ[R]
      laurentTerm R N a (k + 1) × laurentTerm R N b k where
  toFun x :=
    (⟨x.1 (-1) 0, by
      have h := (x.2 (-1) 0).1 (by simp [allSlots, twistHomTwoTermData, twoTermPolyData])
      simpa [twistHomTwoTermData, twoTermPolyData] using h⟩,
     ⟨x.1 0 0, by
      have h := (x.2 0 0).1 (by simp [allSlots, twistHomTwoTermData, twoTermPolyData])
      simpa [twistHomTwoTermData, twoTermPolyData] using h⟩)
  invFun uv := ⟨fun j l => if l = 0 then if j = -1 then uv.1.1 else
      if j = 0 then uv.2.1 else 0 else 0, by
    intro j l
    dsimp only
    constructor
    · intro hl
      change l < (if j = -1 ∨ j = 0 then 1 else 0) at hl
      have hj : j = -1 ∨ j = 0 := by
        by_contra hn
        simp [hn] at hl
      have hl0 : l = 0 := by simp [hj] at hl; omega
      subst l
      rcases hj with rfl | rfl
      · simpa [twistHomTwoTermData, twoTermPolyData] using uv.1.2
      · simpa [twistHomTwoTermData, twoTermPolyData] using uv.2.2
    · intro hl
      split_ifs with hl0 hj1 hj0
      · subst l; subst j
        exact False.elim (hl (by simp [allSlots, twistHomTwoTermData, twoTermPolyData]))
      · subst l; subst j
        exact False.elim (hl (by simp [allSlots, twistHomTwoTermData, twoTermPolyData]))
      · rfl
      · rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext j l
    dsimp only
    split_ifs with hl hj1 hj0
    · subst l; subst j; rfl
    · subst l; subst j; rfl
    · exact (twoTermTotal_outside f hN k j l x (by tauto)).symm
    · exact (twoTermTotal_outside f hN k j l x (by tauto)).symm
  right_inv uv := by
    apply Prod.ext <;> apply Subtype.ext <;> simp
  map_add' x y := by
    apply Prod.ext <;> rfl
  map_smul' r x := by
    apply Prod.ext <;> rfl

lemma twoTermTotal_d_source (k : ℤ) (x : (twistHomTwoTermTotal f hN).X k) :
    (((twistHomTwoTermTotal f hN).d k (k + 1)).hom x).1 (-1) 0 =
      -((constSys (Fin (N + 1)) R).d (x.1 (-1) 0)) := by
  change (((totT R N _ _ _).complex.d k (k + 1)).hom x).val (-1) 0 = _
  rw [GradedCx.complex_d_succ_apply]
  change totD _ _ _ _ x.1 (-1) 0 = _
  simp [totD_apply, allSlots, twistHomTwoTermData, twoTermPolyData]

lemma twoTermTotal_d_target (k : ℤ) (x : (twistHomTwoTermTotal f hN).X k) :
    (((twistHomTwoTermTotal f hN).d k (k + 1)).hom x).1 0 0 =
      (constSys (Fin (N + 1)) R).d (x.1 0 0) +
        mulCochain (chartSigma f 0) (x.1 (-1) 0) := by
  change (((totT R N _ _ _).complex.d k (k + 1)).hom x).val 0 0 = _
  rw [GradedCx.complex_d_succ_apply]
  change totD _ _ _ _ x.1 0 0 = _
  simp [totD_apply, allSlots, twistHomTwoTermData, twoTermPolyData]

def twoTermLaurentConeComponentIso (k : ℤ) :
    (twistHomTwoTermTotal f hN).X k ≅
      (CochainComplex.mappingCone (twistHomLaurentMap f hN)).X k :=
  (twoTermTotalCoordinates f hN k).toModuleIso ≪≫
    (ModuleCat.biprodIsoProd ((laurentCx R N a).complex.X (k + 1))
      ((laurentCx R N b).complex.X k)).symm ≪≫
    (homotopyCofiber.XIsoBiprod (twistHomLaurentMap f hN) k (k + 1) rfl).symm

lemma twoTermLaurentConeComponent_fst (k : ℤ) :
    (twoTermLaurentConeComponentIso f hN k).hom ≫
      homotopyCofiber.fstX (twistHomLaurentMap f hN) k (k + 1) rfl =
    ModuleCat.ofHom ((LinearMap.fst R _ _).comp
      (twoTermTotalCoordinates f hN k).toLinearMap) := by
  simp [twoTermLaurentConeComponentIso, homotopyCofiber.fstX, Category.assoc] <;> rfl

lemma twoTermLaurentConeComponent_snd (k : ℤ) :
    (twoTermLaurentConeComponentIso f hN k).hom ≫
      homotopyCofiber.sndX (twistHomLaurentMap f hN) k =
    ModuleCat.ofHom ((LinearMap.snd R _ _).comp
      (twoTermTotalCoordinates f hN k).toLinearMap) := by
  have hs : ∀ (j : ℤ) (hj : (ComplexShape.up ℤ).Rel k j),
      homotopyCofiber.sndX (twistHomLaurentMap f hN) k =
        (homotopyCofiber.XIsoBiprod (twistHomLaurentMap f hN) k j hj).hom ≫ biprod.snd := by
    intro j hj
    obtain rfl := (ComplexShape.up ℤ).next_eq' hj
    simp [homotopyCofiber.sndX, dif_pos hj]
  rw [hs (k + 1) rfl]
  simp [twoTermLaurentConeComponentIso, Category.assoc] <;> rfl

/-- The polynomial two-column total is the actual Laurent mapping cone, with
the negative vertical source differential and positive horizontal differential. -/
def twoTermLaurentConeIso :
    twistHomTwoTermTotal f hN ≅ CochainComplex.mappingCone (twistHomLaurentMap f hN) :=
  HomologicalComplex.Hom.isoOfComponents (twoTermLaurentConeComponentIso f hN) (by
    intro k l hkl
    change k + 1 = l at hkl
    subst l
    apply homotopyCofiber.ext_to_X (twistHomLaurentMap f hN) (k + 1) ((k + 1) + 1) rfl
    · change ((twoTermLaurentConeComponentIso f hN k).hom ≫
        homotopyCofiber.d (twistHomLaurentMap f hN) k (k + 1)) ≫ _ = _
      rw [Category.assoc, homotopyCofiber.d_fstX _ k (k + 1) ((k + 1) + 1) rfl rfl, Preadditive.comp_neg,
        ← Category.assoc, twoTermLaurentConeComponent_fst, Category.assoc,
        twoTermLaurentConeComponent_fst]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change -((((laurentCx R N a).complex.d (k + 1) ((k + 1) + 1)).hom
        (twoTermTotalCoordinates f hN k x).1).1) =
          (((twistHomTwoTermTotal f hN).d k (k + 1)).hom x).1 (-1) 0
      rw [GradedCx.complex_d_succ_apply, twoTermTotal_d_source]
      rfl
    · change ((twoTermLaurentConeComponentIso f hN k).hom ≫
        homotopyCofiber.d (twistHomLaurentMap f hN) k (k + 1)) ≫ _ = _
      rw [Category.assoc, homotopyCofiber.d_sndX _ k (k + 1) rfl, Preadditive.comp_add,
        ← Category.assoc, twoTermLaurentConeComponent_fst, ← Category.assoc,
        twoTermLaurentConeComponent_snd, Category.assoc,
        twoTermLaurentConeComponent_snd]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (((twistHomLaurentMap f hN).f (k + 1)).hom
        (twoTermTotalCoordinates f hN k x).1).1 +
          (((laurentCx R N b).complex.d k (k + 1)).hom
            (twoTermTotalCoordinates f hN k x).2).1 =
        (((twistHomTwoTermTotal f hN).d k (k + 1)).hom x).1 0 0
      rw [GradedCx.complex_d_succ_apply, twoTermTotal_d_target]
      exact add_comm _ _)

/-- The mapping cone of the actual sheaf-induced Cech map. -/
def twistHomActualCechCone : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.mappingCone (twistHomCechMap f)

def twistHomLaurentConeToCechCone :
    CochainComplex.mappingCone (twistHomLaurentMap f hN) ⟶ twistHomActualCechCone f :=
  CochainComplex.mappingCone.map _ _ (twistLaurentCechIso R N a).hom
    (twistLaurentCechIso R N b).hom (twistLaurentToCech_naturality f hN).symm

lemma twistLaurentCechIso_inv_naturality :
    twistHomCechMap f ≫ (twistLaurentCechIso R N b).inv =
      (twistLaurentCechIso R N a).inv ≫ twistHomLaurentMap f hN := by
  apply (cancel_mono (twistLaurentCechIso R N b).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  change twistHomCechMap f = (twistLaurentCechIso R N a).inv ≫
    (twistHomLaurentMap f hN ≫ twistLaurentToCech R N b)
  rw [← twistLaurentToCech_naturality]
  change _ = (twistLaurentCechIso R N a).inv ≫
    ((twistLaurentCechIso R N a).hom ≫ twistHomCechMap f)
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

def twistHomCechConeToLaurentCone :
    twistHomActualCechCone f ⟶ CochainComplex.mappingCone (twistHomLaurentMap f hN) :=
  CochainComplex.mappingCone.map _ _ (twistLaurentCechIso R N a).inv
    (twistLaurentCechIso R N b).inv (twistLaurentCechIso_inv_naturality f hN)

/-- The cone isomorphism is induced by the literal naturality square. -/
def twistHomLaurentCechConeIso :
    CochainComplex.mappingCone (twistHomLaurentMap f hN) ≅ twistHomActualCechCone f where
  hom := twistHomLaurentConeToCechCone f hN
  inv := twistHomCechConeToLaurentCone f hN
  hom_inv_id := by
    unfold twistHomLaurentConeToCechCone twistHomCechConeToLaurentCone
    rw [← CochainComplex.mappingCone.map_comp]
    simpa using CochainComplex.mappingCone.map_id (twistHomLaurentMap f hN)
  inv_hom_id := by
    unfold twistHomLaurentConeToCechCone twistHomCechConeToLaurentCone
    rw [← CochainComplex.mappingCone.map_comp]
    simpa using CochainComplex.mappingCone.map_id (twistHomCechMap f)

/-- The full two-column polynomial model realizes the actual sheaf Cech mapping cone. -/
def twistHomTwoTermActualCechIso :
    twistHomTwoTermTotal f hN ≅ twistHomActualCechCone f :=
  twoTermLaurentConeIso f hN ≪≫ twistHomLaurentCechConeIso f hN

/-- Trace duality with the literal sheaf Cech mapping cone as the primal target. -/
def twistHomActualConeTraceMap :
    twistHomTwoTermDualTotal f hN ⟶ dualCx (twistHomActualCechCone f) N :=
  twistHomTwoTermTraceMap f hN ≫ dualCxMap (twistHomTwoTermActualCechIso f hN).inv

theorem twistHomActualConeTraceMap_quasiIso :
    QuasiIso (twistHomActualConeTraceMap f hN) := by
  haveI := twistHomTwoTermTraceMap_quasiIso f hN
  haveI : IsIso (dualCxMap (N := (N : ℤ)) (twistHomTwoTermActualCechIso f hN).inv) := by
    haveI : ∀ k, IsIso ((dualCxMap (N := (N : ℤ))
        (twistHomTwoTermActualCechIso f hN).inv).f k) := by
      intro k
      haveI : IsIso ((twistHomTwoTermActualCechIso f hN).inv.f ((N : ℤ) - k)) :=
        (HomologicalComplex.Hom.isoApp (twistHomTwoTermActualCechIso f hN) ((N : ℤ) - k)).isIso_inv
      exact dualCxMap_f_isIso _ _ _
    exact HomologicalComplex.Hom.isIso_of_components _
  exact inferInstanceAs (QuasiIso (_ ≫ _))

variable (R) in
/-- Full X0 regression on the actual cone of O(-3) → O(-2), including the
horizontal map, cone sign, and literal coordinate naturality. -/
theorem p1X0ActualConeTraceMap_quasiIso :
    QuasiIso (twistHomActualConeTraceMap (p1X0TwistMap R) (by decide)) :=
  twistHomActualConeTraceMap_quasiIso _ _

end ArithCoh.PNSerre
