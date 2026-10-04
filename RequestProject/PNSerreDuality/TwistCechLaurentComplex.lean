module

public import RequestProject.PNSerreDuality.TwistCechLaurentEquiv
public import RequestProject.PNSerreDuality.TwistHomLaurent
public import RequestProject.PNCohomology.TwistResolution
public import Mathlib.Algebra.Homology.Embedding.HomEquiv

/-! The actual integer-graded twist Cech complex is isomorphic to its Laurent
coordinate complex. This is the term comparison used by the two-column tests. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset HomologicalComplex
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ)

def twistLaurentToCechNat (n : ℤ) :
    (laurentCx R N n).complex.restriction ComplexShape.embeddingUpNat ⟶
      sheafCechComplex (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N) where
  f q := ModuleCat.ofHom (twistCechLaurentEquiv R N n q).symm.toLinearMap
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    rw [show (sheafCechComplex (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N)).d
        i (i + 1) = ModuleCat.ofHom (concentratedDifferential
          (baseCechSystem (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N)) (i + 1))
      from by simp only [sheafCechComplex, systemCechComplex, CochainComplex.of_d]]
    apply (twistCechLaurentEquiv R N n (i + 1)).injective
    apply Subtype.ext
    change (twistCechLaurentEquiv R N n (i + 1)
      (concentratedDifferential
        (baseCechSystem (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N))
        (i + 1) ((twistCechLaurentEquiv R N n i).symm x))).1 = _
    rw [twistCechLaurentEquiv_d, LinearEquiv.apply_symm_apply]
    change _ = (twistCechLaurentEquiv R N n (i + 1)
      ((twistCechLaurentEquiv R N n (i + 1)).symm
        (((laurentCx R N n).complex.d i (i + 1)).hom x))).1
    rw [LinearEquiv.apply_symm_apply, GradedCx.complex_d_succ_apply]
    rfl

lemma twistLaurentToCechNat_hasLift (n : ℤ) :
    ComplexShape.embeddingUpNat.HasLift (twistLaurentToCechNat R N n) := by
  intro j hj i' hi
  have hj0 : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => exact False.elim (hj.2 j (by simp [ComplexShape.up_Rel]))
  subst j
  have hi' : i' = -1 := by
    change i' + 1 = (0 : ℤ) at hi
    omega
  subst i'
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x = 0 := Subtype.ext (eq_zero_of_mem_laurentTerm_neg x.2 (by decide))
  subst x
  simp

/-- Reconstruction of actual sections, extended by zero in negative Cech degrees. -/
def twistLaurentToCech (n : ℤ) :
    (laurentCx R N n).complex ⟶
      sheafCechComplexZ (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N) :=
  ComplexShape.embeddingUpNat.liftExtend (twistLaurentToCechNat R N n)
    (twistLaurentToCechNat_hasLift R N n)

instance twistLaurentToCech_isIso (n : ℤ) : IsIso (twistLaurentToCech R N n) := by
  haveI : ∀ k, IsIso ((twistLaurentToCech R N n).f k) := by
    intro k
    by_cases hk : 0 ≤ k
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      apply (ComplexShape.embeddingUpNat.isIso_liftExtend_f_iff
        (twistLaurentToCechNat R N n) (twistLaurentToCechNat_hasLift R N n)
        (i := q) (i' := (q : ℤ)) rfl).2
      apply (ConcreteCategory.isIso_iff_bijective _).2
      exact (twistCechLaurentEquiv R N n q).symm.bijective
    · haveI : Subsingleton ((laurentCx R N n).complex.X k) := ⟨fun x y => by
        apply Subtype.ext
        exact (eq_zero_of_mem_laurentTerm_neg x.2 (by omega)).trans
          (eq_zero_of_mem_laurentTerm_neg y.2 (by omega)).symm⟩
      haveI : Subsingleton
          ((sheafCechComplexZ (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N)).X k) :=
        ModuleCat.isZero_iff_subsingleton.mp
          (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat k
            (fun q => by change (q : ℤ) ≠ k; omega))
      apply (ConcreteCategory.isIso_iff_bijective _).2
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

def twistLaurentCechIso (n : ℤ) :
    (laurentCx R N n).complex ≅
      sheafCechComplexZ (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N) :=
  asIso (twistLaurentToCech R N n)

variable {R N}

/-- Laurent multiplication by the polynomial of the actual sheaf morphism. -/
def twistHomLaurentMap {a b : ℤ} (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    (laurentCx R N a).complex ⟶ (laurentCx R N b).complex :=
  (laurentCx R N a).hom (laurentCx R N b) (fun _ => mulLin R N (chartSigma f 0))
    (fun _ _ hx => mulCochain_mem (twistHom_poly f hN) (by ring) hx)
    (fun _ x _ => (d_mulCochain (chartSigma f 0) x).symm)

/-- The same actual sheaf morphism on integer-graded Cech complexes. -/
def twistHomCechMap {a b : ℤ} (f : PNTwist R N a ⟶ PNTwist R N b) :
    sheafCechComplexZ (baseAction (pnBase R N) (PNTwist R N a)) (pnSys R N) ⟶
      sheafCechComplexZ (baseAction (pnBase R N) (PNTwist R N b)) (pnSys R N) :=
  HomologicalComplex.extendMap
    (sheafCechComplexMap (baseAction (pnBase R N) (PNTwist R N a)) (pnSys R N)
      (baseAction (pnBase R N) (PNTwist R N b))
      ((SheafOfModules.toSheaf _).map f) (toSheaf_map_baseAct_comm _ f))
    ComplexShape.embeddingUpNat

/-- The Laurent coordinate comparison commutes with the actual sheaf map as a
literal cochain-map square, not merely on cohomology. -/
theorem twistLaurentToCech_naturality {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    twistLaurentToCech R N a ≫ twistHomCechMap f =
      twistHomLaurentMap f hN ≫ twistLaurentToCech R N b := by
  apply (ComplexShape.embeddingUpNat.homEquiv _ _).injective
  apply Subtype.ext
  change ComplexShape.embeddingUpNat.homRestrict
      (twistLaurentToCech R N a ≫ twistHomCechMap f) =
    ComplexShape.embeddingUpNat.homRestrict
      (twistHomLaurentMap f hN ≫ twistLaurentToCech R N b)
  rw [twistHomCechMap, ComplexShape.Embedding.homRestrict_comp_extendMap,
    ComplexShape.Embedding.homRestrict_precomp]
  simp only [twistLaurentToCech, ComplexShape.Embedding.homRestrict_liftExtend]
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (twistCechLaurentEquiv R N b q).injective
  apply Subtype.ext
  change ΛC b (mapCochain ((SheafOfModules.toSheaf _).map f) (pnSys R N)
    (fun I => ((twistCechLaurentEquiv R N a q).symm x).1 I)) =
      (twistCechLaurentEquiv R N b q
        ((twistCechLaurentEquiv R N b q).symm
          (((twistHomLaurentMap f hN).f q).hom x))).1
  rw [ΛC_twistHom, LinearEquiv.apply_symm_apply]
  change mulCochain (chartSigma f 0)
    (twistCechLaurentEquiv R N a q ((twistCechLaurentEquiv R N a q).symm x)).1 = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end ArithCoh.PNSerre
