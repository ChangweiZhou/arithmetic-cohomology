module

public import RequestProject.SerreLambda.S3BSerreLaurentColumns
public import RequestProject.SerreLambda.S3BSerreCechDifferential

/-! The actual chain isomorphism from the unchanged all-column Laurent G_F
to the genuine Cech total of the accepted all-column dual sheaf complex.
The degreewise inverse, both differential transports, and the prescribed
original column normalization are explicit. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent ArithCoh.TwistGeneration

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- The accepted all-column dual complex, extended by zero in negative degrees. -/
abbrev s3bSerreDualExtended : CochainComplex (space R N).Modules ℤ :=
  (s3bDualSheafComplex R N F).extend ComplexShape.embeddingUpNat

/-- Canonical coordinates on the actual sheaf extension, followed by the
original Cech functor. -/
def s3bSerreDualComponentEquiv (k : ℤ) (p : Fin (N + 1))
    (hp : 0 ≤ k - (p : ℤ)) :
    serreCechComponent R N (s3bSerreDualExtended R N F) k p ≃ₗ[R]
      actualModuleCochains (s3bAffineDualTerm R N F (k - (p : ℤ)).toNat) p.val :=
  (HomologicalComplex.Hom.isoApp ((serreSheafCechFunctor R N).mapIso
    ((s3bDualSheafComplex R N F).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f (k - (p : ℤ)).toNat = k - (p : ℤ) from
        Int.toNat_of_nonneg hp))) p.val).toLinearEquiv

/-- Negative sheaf columns of the actual component are actual zero objects. -/
theorem s3bSerreDualComponent_isZero (k : ℤ) (p : Fin (N + 1))
    (hp : k - (p : ℤ) < 0) :
    IsZero (serreCechComponent R N (s3bSerreDualExtended R N F) k p) := by
  have hz : IsZero ((s3bSerreDualExtended R N F).X (k - (p : ℤ))) := by
    apply (s3bDualSheafComplex R N F).isZero_extend_X ComplexShape.embeddingUpNat
    intro m
    change (m : ℤ) ≠ k - (p : ℤ)
    omega
  exact (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) p.val).map_isZero
    ((serreSheafCechFunctor R N).map_isZero hz)

open scoped Classical in
/-- Extract one genuine total component with its original column normalization. -/
def s3bSerreDualToComponent (k : ℤ) (p : Fin (N + 1)) :
    (s3bDualTotalCech R N F hN).X k →ₗ[R]
      serreCechComponent R N (s3bSerreDualExtended R N F) k p :=
  if hp : 0 ≤ k - (p : ℤ) then
    (s3bSerreDualComponentEquiv R N F k p hp).symm.toLinearMap.comp
      ((s3bDualColumnSign N (k - (p : ℤ)).toNat : ℤ) •
        s3bDualColumnActual R N F hN (k - (p : ℤ)).toNat p.val k (by omega))
  else 0

open scoped Classical in
/-- Insert one genuine component in its original Laurent column. -/
def s3bSerreDualFromComponent (k : ℤ) (p : Fin (N + 1)) :
    serreCechComponent R N (s3bSerreDualExtended R N F) k p →ₗ[R]
      (s3bDualTotalCech R N F hN).X k :=
  if hp : 0 ≤ k - (p : ℤ) then
    ((s3bDualColumnSign N (k - (p : ℤ)).toNat : ℤ) •
      s3bDualColumnInsert R N F hN (k - (p : ℤ)).toNat p.val k (by omega)).comp
        (s3bSerreDualComponentEquiv R N F k p hp).toLinearMap
  else 0

/-- The two prescribed signs cancel in a fixed genuine component. -/
theorem s3bSerreDualToFromComponent (k : ℤ) (p : Fin (N + 1))
    (c : serreCechComponent R N (s3bSerreDualExtended R N F) k p) :
    s3bSerreDualToComponent R N F hN k p
      (s3bSerreDualFromComponent R N F hN k p c) = c := by
  classical
  by_cases hp : 0 ≤ k - (p : ℤ)
  · simp only [s3bSerreDualToComponent, s3bSerreDualFromComponent, dif_pos hp,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_toLinearMap, map_zsmul,
      smul_smul, Int.units_coe_mul_self, one_smul]
    exact (congrArg (fun z => (s3bSerreDualComponentEquiv R N F k p hp).symm z)
      (s3bDualColumnActual_insert R N F hN (k - (p : ℤ)).toNat p.val k (by omega)
        ((s3bSerreDualComponentEquiv R N F k p hp) c))).trans
      ((s3bSerreDualComponentEquiv R N F k p hp).symm_apply_apply c)
  · haveI := (ModuleCat.isZero_iff_subsingleton).mp
      (s3bSerreDualComponent_isZero R N F k p (by omega))
    exact Subsingleton.elim _ _

/-- Distinct genuine Cech components occupy distinct original Laurent columns. -/
theorem s3bSerreDualToFromComponent_ne (k : ℤ) (p q : Fin (N + 1)) (hpq : p ≠ q)
    (c : serreCechComponent R N (s3bSerreDualExtended R N F) k q) :
    s3bSerreDualToComponent R N F hN k p
      (s3bSerreDualFromComponent R N F hN k q c) = 0 := by
  classical
  by_cases hp : 0 ≤ k - (p : ℤ)
  · by_cases hq : 0 ≤ k - (q : ℤ)
    · have hm : (k - (p : ℤ)).toNat ≠ (k - (q : ℤ)).toNat := by
        intro h
        apply hpq
        apply Fin.ext
        omega
      simp only [s3bSerreDualToComponent, s3bSerreDualFromComponent, dif_pos hp, dif_pos hq,
        LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_toLinearMap, map_zsmul,
        s3bDualColumnActual_insert_other R N F hN _ _ _ _ k _ _ hm,
        smul_zero, map_zero]
    · simp only [s3bSerreDualFromComponent, dif_neg hq, LinearMap.zero_apply, map_zero]
  · simp only [s3bSerreDualToComponent, dif_neg hp, LinearMap.zero_apply]

/-- A reconstructed component has no coefficients in a different original column. -/
theorem s3bSerreDualFromComponent_other (k : ℤ) (p : Fin (N + 1)) (j : ℤ)
    (hj : j ≠ k - (p : ℤ))
    (c : serreCechComponent R N (s3bSerreDualExtended R N F) k p) (l : ℕ) :
    (s3bSerreDualFromComponent R N F hN k p c).1 j l = 0 := by
  classical
  by_cases hp : 0 ≤ k - (p : ℤ)
  · have hj' : j ≠ ((k - (p : ℤ)).toNat : ℤ) := by omega
    simp only [s3bSerreDualFromComponent, dif_pos hp, LinearMap.comp_apply,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      s3bDualColumnInsert_other R N F hN _ _ k _ _ j hj' l, smul_zero]
  · simp only [s3bSerreDualFromComponent, dif_neg hp, LinearMap.zero_apply,
      Submodule.coe_zero, Pi.zero_apply]

/-- Literal insertion after literal extraction recovers every original slot. -/
theorem s3bDualColumnInsert_actual_same (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (x : (s3bDualTotalCech R N F hN).X k) (l : ℕ) :
    (s3bDualColumnInsert R N F hN m q k hk
      (s3bDualColumnActual R N F hN m q k hk x)).1 (m : ℤ) l = x.1 (m : ℤ) l := by
  classical
  by_cases hl : l < (resolutionPresentation R N F m).rank
  · have h := s3bDualColumnInsert_same R N F hN m q k hk
      (s3bDualColumnActual R N F hN m q k hk x) ⟨l, hl⟩
    rw [s3bDualColumnActual_laurent] at h
    exact h
  · have hx : x.1 (m : ℤ) l = 0 := by
      apply (x.2 (m : ℤ) l).2
      change ¬ l < s3bRank R N F (-(m : ℤ))
      rwa [s3bRank_nat R N F m rfl]
    simp [s3bDualColumnInsert, hl, hx]

/-- Projection and reconstruction recover the original, unsigned coefficient. -/
theorem s3bSerreDualFromToComponent_same (k : ℤ) (p : Fin (N + 1))
    (hp : 0 ≤ k - (p : ℤ)) (x : (s3bDualTotalCech R N F hN).X k) (l : ℕ) :
    (s3bSerreDualFromComponent R N F hN k p
      (s3bSerreDualToComponent R N F hN k p x)).1 (k - (p : ℤ)) l =
        x.1 (k - (p : ℤ)) l := by
  classical
  have he : ((k - (p : ℤ)).toNat : ℤ) = k - (p : ℤ) := Int.toNat_of_nonneg hp
  simp only [s3bSerreDualFromComponent, s3bSerreDualToComponent, dif_pos hp,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    map_zsmul, smul_smul, Int.units_coe_mul_self, one_smul]
  simpa only [he] using
    s3bDualColumnInsert_actual_same R N F hN (k - (p : ℤ)).toNat p.val k (by omega) x l

/-- Every original all-column cochain is reconstructed from the finite Cech cover. -/
theorem s3bSerreDualFromToComponents (k : ℤ) (x : (s3bDualTotalCech R N F hN).X k) :
    (∑ p : Fin (N + 1), s3bSerreDualFromComponent R N F hN k p
      (s3bSerreDualToComponent R N F hN k p x)) = x := by
  classical
  apply Subtype.ext
  funext j l
  simp only [Submodule.coe_sum, Finset.sum_apply]
  by_cases hj : 0 ≤ j ∧ 0 ≤ k - j ∧ k - j ≤ (N : ℤ)
  · let p : Fin (N + 1) := ⟨(k - j).toNat, by omega⟩
    have hp : (p : ℤ) = k - j := by
      change ((k - j).toNat : ℤ) = k - j
      exact Int.toNat_of_nonneg hj.2.1
    rw [Finset.sum_eq_single p]
    · have he : j = k - (p : ℤ) := by omega
      rw [he]
      exact s3bSerreDualFromToComponent_same R N F hN k p (by omega) x l
    · intro q hq hqp
      exact s3bSerreDualFromComponent_other R N F hN k q j (by
        intro he
        apply hqp
        apply Fin.ext
        omega) _ l
    · simp
  · have hx : x.1 j l = 0 := by
      by_cases hneg : j < 0
      · exact s3bDualTotal_column_neg R N F hN k j hneg x l
      · exact s3bDualTotal_column_outside R N F hN k j x l (by omega)
    rw [hx]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : 0 ≤ k - (p : ℤ)
    · exact s3bSerreDualFromComponent_other R N F hN k p j (by omega) _ l
    · simp only [s3bSerreDualFromComponent, dif_neg hp, LinearMap.zero_apply,
        Submodule.coe_zero, Pi.zero_apply]

/-- All genuine components, retaining the prescribed signs and every dual column. -/
def s3bSerreDualComponentsEquiv (k : ℤ) :
    (s3bDualTotalCech R N F hN).X k ≃ₗ[R]
      (∀ p : Fin (N + 1), serreCechComponent R N (s3bSerreDualExtended R N F) k p) where
  toFun x p := s3bSerreDualToComponent R N F hN k p x
  invFun c := ∑ p, s3bSerreDualFromComponent R N F hN k p (c p)
  left_inv := s3bSerreDualFromToComponents R N F hN k
  right_inv c := by
    classical
    funext p
    change s3bSerreDualToComponent R N F hN k p
      (∑ q, s3bSerreDualFromComponent R N F hN k q (c q)) = c p
    rw [map_sum, Finset.sum_eq_single p]
    · exact s3bSerreDualToFromComponent R N F hN k p (c p)
    · intro q hq hqp
      exact s3bSerreDualToFromComponent_ne R N F hN k p q hqp.symm (c q)
    · simp
  map_add' x y := by
    funext p
    exact map_add (s3bSerreDualToComponent R N F hN k p) x y
  map_smul' r x := by
    funext p
    exact map_smul (s3bSerreDualToComponent R N F hN k p) r x

/-- Degreewise identification with Mathlib's genuine total of the actual dual sheaf complex. -/
def s3bSerreDualTotalEquiv (k : ℤ) :
    (s3bDualTotalCech R N F hN).X k ≃ₗ[R]
      (serreCechTotal R N (s3bSerreDualExtended R N F)).X k :=
  (s3bSerreDualComponentsEquiv R N F hN k).trans
    (serreCechTotalComponentsEquiv R N (s3bSerreDualExtended R N F) k).symm

/-- In the actual total coordinate, the comparison is exactly the prescribed column map. -/
theorem s3bSerreDualTotalEquiv_projection (k : ℤ) (p : Fin (N + 1))
    (x : (s3bDualTotalCech R N F hN).X k) :
    (serreCechComponentProjection R N (s3bSerreDualExtended R N F) k p).hom
      (s3bSerreDualTotalEquiv R N F hN k x) = s3bSerreDualToComponent R N F hN k p x := by
  exact congrFun (LinearEquiv.apply_symm_apply
    (serreCechTotalComponentsEquiv R N (s3bSerreDualExtended R N F) k)
    (s3bSerreDualComponentsEquiv R N F hN k x)) p

end ArithCoh.SerreLambda

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- The original Cech step on actual cochains of a dual term. -/
def s3bDualCechDifferential (m q : ℕ) :
    actualModuleCochains (s3bAffineDualTerm R N F m) q →ₗ[R]
      actualModuleCochains (s3bAffineDualTerm R N F m) (q + 1) :=
  concentratedDifferential
    (baseCechSystem (baseAction (pnBase R N) (s3bAffineDualTerm R N F m)) (pnSys R N))
    (q + 1)

/-- The unchanged dual-column coefficients intertwine the actual Cech step. -/
theorem s3bDualCechLaurentEquiv_cech (m q : ℕ)
    (c : actualModuleCochains (s3bAffineDualTerm R N F m) q)
    (b : Fin (resolutionPresentation R N F m).rank) :
    (s3bDualCechLaurentEquiv R N F m (q + 1)
      (s3bDualCechDifferential R N F m q c) b).1 =
      (constSys (Fin (N + 1)) R).d (s3bDualCechLaurentEquiv R N F m q c b).1 :=
  twistSumCechLaurentEquiv_d
    (fun _ : Fin (resolutionPresentation R N F m).rank => s3bAffineDualDegree R N F m) q c b

/-- In positive Cech and positive sheaf degrees both actual differential terms occur. -/
theorem s3bDualColumnActual_d_succ_succ (m q : ℕ) (k : ℤ)
    (hk : k = (m : ℤ) + q + 1) (x : (s3bDualTotalCech R N F hN).X k) :
    s3bDualColumnActual R N F hN (m + 1) (q + 1) (k + 1) (by omega)
      (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) =
      s3bDualCechDifferential R N F (m + 1) q
        (s3bDualColumnActual R N F hN (m + 1) q k (by omega) x) +
      (((N : ℤ) - k).negOnePow : ℤ) •
        moduleCechLinearMap (s3bDualSheafDifferential R N F m) (q + 1)
          (s3bDualColumnActual R N F hN m (q + 1) k (by omega) x) := by
  apply (s3bDualCechLaurentEquiv R N F (m + 1) (q + 1)).injective
  rw [s3bDualColumnActual_laurent, map_add, map_zsmul]
  funext b
  apply Subtype.ext
  change _ = _ + _ • _
  rw [s3bDualCechLaurentEquiv_cech, s3bDualCechLaurentEquiv_differential,
    s3bDualColumnActual_laurent, s3bDualColumnActual_laurent]
  exact s3bDualTotal_d_column_succ R N F hN m k x b

/-- The initial sheaf column has only the original Cech differential. -/
theorem s3bDualColumnActual_d_zero_succ (q : ℕ) (k : ℤ) (hk : k = q)
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bDualColumnActual R N F hN 0 (q + 1) (k + 1) (by omega)
      (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) =
      s3bDualCechDifferential R N F 0 q
        (s3bDualColumnActual R N F hN 0 q k (by omega) x) := by
  apply (s3bDualCechLaurentEquiv R N F 0 (q + 1)).injective
  rw [s3bDualColumnActual_laurent]
  funext b
  apply Subtype.ext
  rw [s3bDualCechLaurentEquiv_cech, s3bDualColumnActual_laurent]
  exact s3bDualTotal_d_column_zero R N F hN k x b

/-- The initial Cech degree has only the original signed sheaf differential. -/
theorem s3bDualColumnActual_d_succ_zero (m : ℕ) (k : ℤ) (hk : k = m)
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bDualColumnActual R N F hN (m + 1) 0 (k + 1) (by omega)
      (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) =
      (((N : ℤ) - k).negOnePow : ℤ) •
        moduleCechLinearMap (s3bDualSheafDifferential R N F m) 0
          (s3bDualColumnActual R N F hN m 0 k (by omega) x) := by
  apply (s3bDualCechLaurentEquiv R N F (m + 1) 0).injective
  rw [s3bDualColumnActual_laurent, map_zsmul]
  funext b
  apply Subtype.ext
  change _ = _ • _
  rw [s3bDualCechLaurentEquiv_differential, s3bDualColumnActual_laurent]
  have hd := s3bDualTotal_d_column_succ R N F hN m k x b
  rw [s3bDualTotal_column_outside R N F hN k ((m + 1 : ℕ) : ℤ) x b
    (Or.inl (by omega)), map_zero, zero_add] at hd
  exact hd

/-- The bottom-left component receives no differential. -/
theorem s3bDualColumnActual_d_zero_zero (k : ℤ) (hk : k + 1 = 0)
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bDualColumnActual R N F hN 0 0 (k + 1) (by omega)
      (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) = 0 := by
  apply (s3bDualCechLaurentEquiv R N F 0 0).injective
  rw [s3bDualColumnActual_laurent, map_zero]
  funext b
  apply Subtype.ext
  have hd := s3bDualTotal_d_column_zero R N F hN k x b
  rw [s3bDualTotal_column_outside R N F hN k 0 x b (Or.inl (by omega)), map_zero] at hd
  exact hd

/-- The actual horizontal coefficient satisfies exactly the required normalization. -/
theorem s3bDualColumnSign_actual_coefficient (m q : ℕ) (k : ℤ)
    (hk : k = (m : ℤ) + q) :
    (s3bDualColumnSign N (m + 1) : ℤ) * (((N : ℤ) - k).negOnePow : ℤ) =
      ((q : ℤ).negOnePow : ℤ) * (s3bDualColumnSign N m : ℤ) := by
  subst k
  exact congrArg (fun u : ℤˣ => (u : ℤ)) (s3bDualColumnSign_totalCoefficient N m q)

end ArithCoh.PNSerre


namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- Cech coordinates of a specified retained natural sheaf column. -/
def s3bDualSheafCechEquiv (m q : ℕ) (j : ℤ) (hj : (m : ℤ) = j) :
    actualModuleCochains ((s3bSerreDualExtended R N F).X j) q ≃ₗ[R]
      actualModuleCochains (s3bAffineDualTerm R N F m) q :=
  (HomologicalComplex.Hom.isoApp ((serreSheafCechFunctor R N).mapIso
    ((s3bDualSheafComplex R N F).extendXIso ComplexShape.embeddingUpNat hj)) q).toLinearEquiv

/-- The extension transport is a map of the original Cech complexes. -/
theorem s3bDualSheafCechEquiv_cech (m q : ℕ) (j : ℤ) (hj : (m : ℤ) = j)
    (x : actualModuleCochains ((s3bSerreDualExtended R N F).X j) q) :
    s3bDualSheafCechEquiv R N F m (q + 1) j hj
      (concentratedDifferential (baseCechSystem
        (baseAction (pnBase R N) ((s3bSerreDualExtended R N F).X j)) (pnSys R N)) (q + 1) x) =
      s3bDualCechDifferential R N F m q (s3bDualSheafCechEquiv R N F m q j hj x) := by
  exact moduleCechLinearMap_d
    ((s3bDualSheafComplex R N F).extendXIso ComplexShape.embeddingUpNat hj).hom q x

/-- The extension transport keeps exactly the accepted sheaf differential. -/
theorem s3bDualSheafCechEquiv_sheaf (m q : ℕ) (j j' : ℤ)
    (hj : (m : ℤ) = j) (hj' : ((m + 1 : ℕ) : ℤ) = j')
    (x : actualModuleCochains ((s3bSerreDualExtended R N F).X j) q) :
    s3bDualSheafCechEquiv R N F (m + 1) q j' hj'
      (moduleCechLinearMap ((s3bSerreDualExtended R N F).d j j') q x) =
      moduleCechLinearMap (s3bDualSheafDifferential R N F m) q
        (s3bDualSheafCechEquiv R N F m q j hj x) := by
  have hd : (s3bSerreDualExtended R N F).d j j' ≫
      ((s3bDualSheafComplex R N F).extendXIso ComplexShape.embeddingUpNat hj').hom =
    ((s3bDualSheafComplex R N F).extendXIso ComplexShape.embeddingUpNat hj).hom ≫
      s3bDualSheafDifferential R N F m := by
    rw [HomologicalComplex.extend_d_eq _ _ hj hj', s3bDualSheafComplex_d]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change moduleCechLinearMap
      ((s3bDualSheafComplex R N F).extendXIso ComplexShape.embeddingUpNat hj').hom q
      (moduleCechLinearMap ((s3bSerreDualExtended R N F).d j j') q x) =
    moduleCechLinearMap (s3bDualSheafDifferential R N F m) q
      (moduleCechLinearMap
        ((s3bDualSheafComplex R N F).extendXIso ComplexShape.embeddingUpNat hj).hom q x)
  have h := congrArg (fun f => moduleCechLinearMap f q) hd
  dsimp only at h
  rw [← moduleCechLinearMap_comp, ← moduleCechLinearMap_comp] at h
  exact congrArg (fun f => f x) h

/-- Equal integer descriptions of a fixed original column give identical maps. -/
theorem s3bDualSheafCechEquiv_transport (m q : ℕ) (j j' : ℤ)
    (hj : (m : ℤ) = j) (hj' : (m : ℤ) = j')
    (x : actualModuleCochains ((s3bSerreDualExtended R N F).X j) q) :
    s3bDualSheafCechEquiv R N F m q j' hj'
      ((eqToHom (congrArg (fun a : ℤ =>
        ((serreSheafCechFunctor R N).obj ((s3bSerreDualExtended R N F).X a)).X q)
        (hj.symm.trans hj'))).hom x) =
    s3bDualSheafCechEquiv R N F m q j hj x := by
  subst j
  subst j'
  rfl

/-- The concrete retained column identifies the prescribed component projection. -/
theorem s3bDualSheafCechEquiv_toComponent (m : ℕ) (k : ℤ) (p : Fin (N + 1))
    (hk : k = (m : ℤ) + p) (x : (s3bDualTotalCech R N F hN).X k) :
    s3bDualSheafCechEquiv R N F m p.val (k - (p : ℤ)) (by omega)
      (s3bSerreDualToComponent R N F hN k p x) =
    (s3bDualColumnSign N m : ℤ) •
      s3bDualColumnActual R N F hN m p.val k hk x := by
  classical
  have hp : 0 ≤ k - (p : ℤ) := by omega
  have hm : (k - (p : ℤ)).toNat = m := by omega
  subst m
  simp only [s3bSerreDualToComponent, dif_pos hp, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap]
  exact (s3bSerreDualComponentEquiv R N F k p hp).apply_symm_apply _

/-- Original sheaf differential in canonical retained component coordinates. -/
theorem s3bDualSheafCechEquiv_component_sheaf (m : ℕ) (k : ℤ) (p : Fin (N + 1))
    (hk : k = (m : ℤ) + p)
    (x : serreCechComponent R N (s3bSerreDualExtended R N F) k p) :
    s3bDualSheafCechEquiv R N F (m + 1) p.val ((k + 1) - (p : ℤ)) (by omega)
      ((serreCechComponentSheafDifferential R N (s3bSerreDualExtended R N F) k p).hom x) =
    moduleCechLinearMap (s3bDualSheafDifferential R N F m) p.val
      (s3bDualSheafCechEquiv R N F m p.val (k - (p : ℤ)) (by omega) x) :=
  s3bDualSheafCechEquiv_sheaf R N F m p.val _ _ (by omega) (by omega) x

/-- Original Cech differential in canonical retained component coordinates. -/
theorem s3bDualSheafCechEquiv_component_cech (m : ℕ) (k : ℤ)
    (p q : Fin (N + 1)) (hk : k = (m : ℤ) + p) (hpq : p.val + 1 = q.val)
    (x : serreCechComponent R N (s3bSerreDualExtended R N F) k p) :
    s3bDualSheafCechEquiv R N F m q.val ((k + 1) - (q : ℤ)) (by omega)
      ((serreCechComponentCechBlock R N (s3bSerreDualExtended R N F) k p q).hom x) =
    (((serreSheafCechFunctor R N).obj (s3bAffineDualTerm R N F m)).d p.val q.val).hom
      (s3bDualSheafCechEquiv R N F m p.val (k - (p : ℤ)) (by omega) x) := by
  rw [serreCechComponentCechBlock_next R N _ k p q (by omega)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  have ht := s3bDualSheafCechEquiv_transport R N F m q.val
    (k - (p : ℤ)) ((k + 1) - (q : ℤ)) (by omega) (by omega)
    ((((serreSheafCechFunctor R N).obj ((s3bSerreDualExtended R N F).X
      (k - (p : ℤ)))).d p.val q.val).hom x)
  apply ht.trans
  have h := (((serreSheafCechFunctor R N).map
    ((s3bDualSheafComplex R N F).extendXIso ComplexShape.embeddingUpNat
      (show (m : ℤ) = k - (p : ℤ) from by omega)).hom).comm p.val q.val)
  exact congrArg (fun f => f.hom x) h.symm

/-- The adjacent natural-degree Cech arrow is the original concentrated differential. -/
theorem s3bDualSheafCech_d (m q : ℕ) :
    (((serreSheafCechFunctor R N).obj (s3bAffineDualTerm R N F m)).d q (q + 1)).hom =
      s3bDualCechDifferential R N F m q := by
  change ((systemCechComplex
    (baseCechSystem (baseAction (pnBase R N) (s3bAffineDualTerm R N F m)) (pnSys R N))).d
      q (q + 1)).hom = _
  unfold systemCechComplex
  rw [CochainComplex.of_d]
  rfl

/-- The actual Cech part of the total, applied to the prescribed comparison coordinates. -/
def s3bSerreDualCechContribution (k : ℤ) (p : Fin (N + 1))
    (x : (s3bDualTotalCech R N F hN).X k) :
    serreCechComponent R N (s3bSerreDualExtended R N F) (k + 1) p :=
  ∑ q : Fin (N + 1),
    (serreCechComponentCechBlock R N (s3bSerreDualExtended R N F) k q p).hom
      (s3bSerreDualToComponent R N F hN k q x)

/-- There is no Cech contribution to degree zero. -/
theorem s3bSerreDualCechContribution_zero (k : ℤ) (hp : 0 < N + 1)
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bSerreDualCechContribution R N F hN k ⟨0, hp⟩ x = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  rw [serreCechComponentCechBlock_eq_zero R N _ k q ⟨0, hp⟩ (by simp; omega)]
  rfl

/-- The sole Cech contribution is the original Cech arrow with the unchanged column sign. -/
theorem s3bSerreDualCechContribution_succ (m q : ℕ) (k : ℤ)
    (hk : k = (m : ℤ) + q) (hp : q + 1 < N + 1)
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bDualSheafCechEquiv R N F m (q + 1) ((k + 1) - ((q + 1 : ℕ) : ℤ)) (by omega)
      (s3bSerreDualCechContribution R N F hN k ⟨q + 1, hp⟩ x) =
    (s3bDualColumnSign N m : ℤ) • s3bDualCechDifferential R N F m q
      (s3bDualColumnActual R N F hN m q k hk x) := by
  classical
  let p : Fin (N + 1) := ⟨q, by omega⟩
  have hsum : s3bSerreDualCechContribution R N F hN k ⟨q + 1, hp⟩ x =
      (serreCechComponentCechBlock R N (s3bSerreDualExtended R N F) k p ⟨q + 1, hp⟩).hom
        (s3bSerreDualToComponent R N F hN k p x) := by
    unfold s3bSerreDualCechContribution
    apply Finset.sum_eq_single p
    · intro a ha hap
      rw [serreCechComponentCechBlock_eq_zero R N _ k a ⟨q + 1, hp⟩ (by
        intro h
        apply hap
        apply Fin.ext
        change a.val = q
        change (a.val : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) at h
        omega)]
      rfl
    · simp
  rw [hsum, s3bDualSheafCechEquiv_component_cech R N F m k p ⟨q + 1, hp⟩ hk rfl,
    s3bDualSheafCechEquiv_toComponent R N F hN m k p hk x,
    s3bDualSheafCech_d, map_zsmul]
  rfl

/-- The negative source column has no sheaf contribution into the initial retained column. -/
theorem s3bSerreDualSheafContribution_initial (k : ℤ) (p : Fin (N + 1))
    (hk : k + 1 = (p : ℤ)) (x : (s3bDualTotalCech R N F hN).X k) :
    (serreCechComponentSheafDifferential R N (s3bSerreDualExtended R N F) k p).hom
      (s3bSerreDualToComponent R N F hN k p x) = 0 := by
  haveI := (ModuleCat.isZero_iff_subsingleton).mp
    (s3bSerreDualComponent_isZero R N F k p (by omega))
  rw [show s3bSerreDualToComponent R N F hN k p x = 0 from Subsingleton.elim _ _, map_zero]

end ArithCoh.SerreLambda


namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- The exact two-term equation in a genuine component of the original total. -/
def s3bSerreDualComponentEquation (k : ℤ) (p : Fin (N + 1))
    (x : (s3bDualTotalCech R N F hN).X k) : Prop :=
    s3bSerreDualToComponent R N F hN (k + 1) p
      (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) =
    s3bSerreDualCechContribution R N F hN k p x +
      (((p : ℤ).negOnePow : ℤ)) •
        (serreCechComponentSheafDifferential R N (s3bSerreDualExtended R N F) k p).hom
          (s3bSerreDualToComponent R N F hN k p x)

/-- The bottom-left component has neither incoming differential. -/
theorem s3bSerreDualComponentEquation_zero_zero (k : ℤ) (hk : k + 1 = 0)
    (hp : 0 < N + 1) (x : (s3bDualTotalCech R N F hN).X k) :
    s3bSerreDualComponentEquation R N F hN k ⟨0, hp⟩ x := by
  unfold s3bSerreDualComponentEquation
  apply (s3bDualSheafCechEquiv R N F 0 0 ((k + 1) - 0) (by omega)).injective
  have hproj :
      s3bDualSheafCechEquiv R N F 0 0 ((k + 1) - 0) (by omega)
        (s3bSerreDualToComponent R N F hN (k + 1) ⟨0, hp⟩
          (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x)) =
      (s3bDualColumnSign N 0 : ℤ) •
        s3bDualColumnActual R N F hN 0 0 (k + 1) (by omega)
          (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) :=
    s3bDualSheafCechEquiv_toComponent R N F hN 0 (k + 1) ⟨0, hp⟩
      (by simpa using hk) _
  refine hproj.trans ?_
  calc
    _ = 0 := (congrArg (fun z => (s3bDualColumnSign N 0 : ℤ) • z)
      (s3bDualColumnActual_d_zero_zero R N F hN k hk x)).trans (smul_zero _)
    _ = _ := by
      rw [s3bSerreDualCechContribution_zero,
        s3bSerreDualSheafContribution_initial R N F hN k ⟨0, hp⟩ hk x,
        smul_zero, zero_add, map_zero]

/-- The initial sheaf column carries only the original Cech step. -/
theorem s3bSerreDualComponentEquation_zero_succ (q : ℕ) (k : ℤ) (hk : k = q)
    (hp : q + 1 < N + 1) (x : (s3bDualTotalCech R N F hN).X k) :
    s3bSerreDualComponentEquation R N F hN k ⟨q + 1, hp⟩ x := by
  unfold s3bSerreDualComponentEquation
  apply (s3bDualSheafCechEquiv R N F 0 (q + 1)
    ((k + 1) - ((q + 1 : ℕ) : ℤ)) (by omega)).injective
  have htarget : k + 1 = (0 : ℤ) + ((q + 1 : ℕ) : ℤ) := by omega
  rw [s3bDualSheafCechEquiv_toComponent R N F hN 0 (k + 1) ⟨q + 1, hp⟩ htarget,
    map_add, map_zsmul,
    s3bSerreDualSheafContribution_initial R N F hN k ⟨q + 1, hp⟩ (by change k + 1 = ((q + 1 : ℕ) : ℤ); omega) x,
    map_zero, smul_zero, add_zero,
    s3bDualColumnActual_d_zero_succ R N F hN q k hk,
    s3bSerreDualCechContribution_succ R N F hN 0 q k (by simpa using hk) hp x]

/-- The initial Cech degree carries only the normalized original sheaf step. -/
theorem s3bSerreDualComponentEquation_succ_zero (m : ℕ) (k : ℤ) (hk : k = m)
    (hp : 0 < N + 1) (x : (s3bDualTotalCech R N F hN).X k) :
    s3bSerreDualComponentEquation R N F hN k ⟨0, hp⟩ x := by
  unfold s3bSerreDualComponentEquation
  apply (s3bDualSheafCechEquiv R N F (m + 1) 0 ((k + 1) - 0) (by omega)).injective
  have htarget : k + 1 = ((m + 1 : ℕ) : ℤ) + (0 : ℤ) := by omega
  have hsource : k = (m : ℤ) + (0 : ℤ) := by omega
  have hproj :
      s3bDualSheafCechEquiv R N F (m + 1) 0 ((k + 1) - 0) (by omega)
        (s3bSerreDualToComponent R N F hN (k + 1) ⟨0, hp⟩
          (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x)) =
      (s3bDualColumnSign N (m + 1) : ℤ) •
        s3bDualColumnActual R N F hN (m + 1) 0 (k + 1) htarget
          (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) :=
    s3bDualSheafCechEquiv_toComponent R N F hN (m + 1) (k + 1) ⟨0, hp⟩ htarget _
  have hrow :
      s3bDualSheafCechEquiv R N F (m + 1) 0 ((k + 1) - 0) (by omega)
        ((serreCechComponentSheafDifferential R N (s3bSerreDualExtended R N F) k ⟨0, hp⟩).hom
          (s3bSerreDualToComponent R N F hN k ⟨0, hp⟩ x)) =
      moduleCechLinearMap (s3bDualSheafDifferential R N F m) 0
        (s3bDualSheafCechEquiv R N F m 0 (k - 0) (by omega)
          (s3bSerreDualToComponent R N F hN k ⟨0, hp⟩ x)) :=
    s3bDualSheafCechEquiv_component_sheaf R N F m k ⟨0, hp⟩ hsource _
  have hproj' :
      s3bDualSheafCechEquiv R N F m 0 (k - 0) (by omega)
        (s3bSerreDualToComponent R N F hN k ⟨0, hp⟩ x) =
      (s3bDualColumnSign N m : ℤ) • s3bDualColumnActual R N F hN m 0 k hsource x :=
    s3bDualSheafCechEquiv_toComponent R N F hN m k ⟨0, hp⟩ hsource x
  have hrow' :
      s3bDualSheafCechEquiv R N F (m + 1) 0 ((k + 1) - 0) (by omega)
        ((serreCechComponentSheafDifferential R N (s3bSerreDualExtended R N F) k ⟨0, hp⟩).hom
          (s3bSerreDualToComponent R N F hN k ⟨0, hp⟩ x)) =
      (s3bDualColumnSign N m : ℤ) •
        moduleCechLinearMap (s3bDualSheafDifferential R N F m) 0
          (s3bDualColumnActual R N F hN m 0 k hsource x) :=
    hrow.trans ((congrArg (moduleCechLinearMap (s3bDualSheafDifferential R N F m) 0)
      hproj').trans (map_zsmul _ _ _))
  refine hproj.trans ?_
  rw [map_add, map_zsmul, s3bSerreDualCechContribution_zero, map_zero, zero_add]
  calc
    _ = (s3bDualColumnSign N (m + 1) : ℤ) •
        ((((N : ℤ) - k).negOnePow : ℤ) •
          moduleCechLinearMap (s3bDualSheafDifferential R N F m) 0
            (s3bDualColumnActual R N F hN m 0 k hsource x)) :=
      congrArg (fun z => (s3bDualColumnSign N (m + 1) : ℤ) • z)
        (s3bDualColumnActual_d_succ_zero R N F hN m k hk x)
    _ = ((0 : ℤ).negOnePow : ℤ) •
        ((s3bDualColumnSign N m : ℤ) •
          moduleCechLinearMap (s3bDualSheafDifferential R N F m) 0
            (s3bDualColumnActual R N F hN m 0 k hsource x)) := by
      rw [smul_smul, smul_smul]
      exact congrArg (fun a : ℤ => a •
        moduleCechLinearMap (s3bDualSheafDifferential R N F m) 0
          (s3bDualColumnActual R N F hN m 0 k hsource x))
        (s3bDualColumnSign_actual_coefficient N m 0 k hsource)
    _ = _ := congrArg (fun z => ((0 : ℤ).negOnePow : ℤ) • z) hrow'.symm

/-- In both positive degrees the literal column recurrence gives exactly the two original steps. -/
theorem s3bSerreDualComponentEquation_succ_succ (m q : ℕ) (k : ℤ)
    (hk : k = (m : ℤ) + q + 1) (hp : q + 1 < N + 1)
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bSerreDualComponentEquation R N F hN k ⟨q + 1, hp⟩ x := by
  unfold s3bSerreDualComponentEquation
  apply (s3bDualSheafCechEquiv R N F (m + 1) (q + 1)
    ((k + 1) - ((q + 1 : ℕ) : ℤ)) (by omega)).injective
  have htarget : k + 1 = ((m + 1 : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ) := by omega
  have hsource : k = (m : ℤ) + ((q + 1 : ℕ) : ℤ) := by omega
  have hcech : k = ((m + 1 : ℕ) : ℤ) + (q : ℤ) := by omega
  rw [s3bDualSheafCechEquiv_toComponent R N F hN (m + 1) (k + 1) ⟨q + 1, hp⟩ htarget,
    map_add, map_zsmul,
    s3bDualSheafCechEquiv_component_sheaf R N F m k ⟨q + 1, hp⟩ hsource,
    s3bDualSheafCechEquiv_toComponent R N F hN m k ⟨q + 1, hp⟩ hsource x,
    map_zsmul, s3bDualColumnActual_d_succ_succ R N F hN m q k hk,
    s3bSerreDualCechContribution_succ R N F hN (m + 1) q k hcech hp x,
    smul_add, smul_smul, smul_smul,
    s3bDualColumnSign_actual_coefficient N m (q + 1) k hsource]

/-- Each prescribed genuine component intertwines both original differential terms. -/
theorem s3bSerreDualToComponent_comm (k : ℤ) (p : Fin (N + 1))
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bSerreDualToComponent R N F hN (k + 1) p
      (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) =
    s3bSerreDualCechContribution R N F hN k p x +
      (((p : ℤ).negOnePow : ℤ)) •
        (serreCechComponentSheafDifferential R N (s3bSerreDualExtended R N F) k p).hom
          (s3bSerreDualToComponent R N F hN k p x) := by
  change s3bSerreDualComponentEquation R N F hN k p x
  by_cases hm : 0 ≤ (k + 1) - (p : ℤ)
  · obtain ⟨m, hmk⟩ : ∃ m : ℕ, k + 1 = (m : ℤ) + (p : ℤ) :=
      ⟨((k + 1) - (p : ℤ)).toNat, by omega⟩
    rcases p with ⟨q, hq⟩
    change k + 1 = (m : ℤ) + (q : ℤ) at hmk
    cases m with
    | zero =>
        cases q with
        | zero => exact s3bSerreDualComponentEquation_zero_zero R N F hN k (by omega) hq x
        | succ q => exact s3bSerreDualComponentEquation_zero_succ R N F hN q k (by omega) hq x
    | succ m =>
        cases q with
        | zero => exact s3bSerreDualComponentEquation_succ_zero R N F hN m k (by omega) hq x
        | succ q => exact s3bSerreDualComponentEquation_succ_succ R N F hN m q k (by omega) hq x
  · unfold s3bSerreDualComponentEquation
    haveI := (ModuleCat.isZero_iff_subsingleton).mp
      (s3bSerreDualComponent_isZero R N F (k + 1) p (by omega))
    exact Subsingleton.elim _ _

/-- The degreewise comparison commutes with the genuine total differential. -/
theorem s3bSerreDualTotalEquiv_comm (k : ℤ)
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bSerreDualTotalEquiv R N F hN (k + 1)
      (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x) =
    ((serreCechTotal R N (s3bSerreDualExtended R N F)).d k (k + 1)).hom
      (s3bSerreDualTotalEquiv R N F hN k x) := by
  apply (serreCechTotalComponentsEquiv R N (s3bSerreDualExtended R N F) (k + 1)).injective
  funext p
  change (serreCechComponentProjection R N (s3bSerreDualExtended R N F) (k + 1) p).hom _ =
    (serreCechComponentProjection R N (s3bSerreDualExtended R N F) (k + 1) p).hom _
  rw [s3bSerreDualTotalEquiv_projection]
  have hd := congrArg (fun f : (serreCechTotal R N (s3bSerreDualExtended R N F)).X k ⟶
    serreCechComponent R N (s3bSerreDualExtended R N F) (k + 1) p =>
      f.hom (s3bSerreDualTotalEquiv R N F hN k x))
    (serreCechTotal_d_projection R N (s3bSerreDualExtended R N F) k p)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_sum,
    ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Units.smul_def] at hd
  rw [hd]
  refine (s3bSerreDualToComponent_comm R N F hN k p x).trans ?_
  apply congrArg₂ (· + ·)
  · unfold s3bSerreDualCechContribution
    apply Finset.sum_congr rfl
    intro q hq
    exact congrArg (serreCechComponentCechBlock R N (s3bSerreDualExtended R N F) k q p).hom
      (s3bSerreDualTotalEquiv_projection R N F hN k q x).symm
  · exact congrArg
      (fun z => (((p : ℤ).negOnePow : ℤ)) •
        (serreCechComponentSheafDifferential R N (s3bSerreDualExtended R N F) k p).hom z)
      (s3bSerreDualTotalEquiv_projection R N F hN k p x).symm

/-- The actual all-column comparison, with the prescribed original column normalization. -/
def s3bSerreDualTotalIso :
    s3bDualTotalCech R N F hN ≅ serreCechTotal R N (s3bSerreDualExtended R N F) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun k => (s3bSerreDualTotalEquiv R N F hN k).toModuleIso) ?_
  intro k l hkl
  have hl : l = k + 1 := hkl.symm
  subst l
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (s3bSerreDualTotalEquiv_comm R N F hN k x).symm

/-- The chain comparison retains exactly the prescribed sign in every original column. -/
theorem s3bSerreDualTotalIso_normalization (m q : ℕ) (hq : q < N + 1)
    (k : ℤ) (hk : k = (m : ℤ) + q) (x : (s3bDualTotalCech R N F hN).X k) :
    s3bDualSheafCechEquiv R N F m q (k - (q : ℤ)) (by omega)
      ((serreCechComponentProjection R N (s3bSerreDualExtended R N F) k ⟨q, hq⟩).hom
        (((s3bSerreDualTotalIso R N F hN).hom.f k).hom x)) =
    (s3bDualColumnSign N m : ℤ) • s3bDualColumnActual R N F hN m q k hk x := by
  change s3bDualSheafCechEquiv R N F m q (k - (q : ℤ)) _
    ((serreCechComponentProjection R N (s3bSerreDualExtended R N F) k ⟨q, hq⟩).hom
      (s3bSerreDualTotalEquiv R N F hN k x)) = _
  rw [s3bSerreDualTotalEquiv_projection]
  exact s3bDualSheafCechEquiv_toComponent R N F hN m k ⟨q, hq⟩ hk x

/-- Integer unit cancellation through the scalar action of the coefficient ring. -/
theorem s3bIntUnit_cast_zsmul_self {M : Type*} [AddCommGroup M] [Module R M]
    (u : ℤˣ) (z : M) : (((u : ℤ) : R) • ((u : ℤ) • z)) = z := by
  rw [Int.cast_smul_eq_zsmul R, smul_smul, Int.units_coe_mul_self, one_smul]

/-- At the curve codimension the actual comparison sign cancels the prescribed
exterior-order reversal on the original coefficient, with no residual unit. -/
theorem s3bSerreDualTotalIso_exterior_reversal (c q : ℕ) (hc : c + 1 = N)
    (hq : q < N + 1) (k : ℤ) (hk : k = (c : ℤ) + q)
    (x : (s3bDualTotalCech R N F hN).X k) :
    (-1 : R) ^ (c * (c - 1) / 2) •
      s3bDualSheafCechEquiv R N F c q (k - (q : ℤ)) (by omega)
        ((serreCechComponentProjection R N (s3bSerreDualExtended R N F) k ⟨q, hq⟩).hom
          (((s3bSerreDualTotalIso R N F hN).hom.f k).hom x)) =
    s3bDualColumnActual R N F hN c q k hk x := by
  rw [s3bSerreDualTotalIso_normalization R N F hN c q hq k hk x,
    ← s3bDualColumnSign_codimension_cast R N c hc]
  exact s3bIntUnit_cast_zsmul_self R (s3bDualColumnSign N c)
    (s3bDualColumnActual R N F hN c q k hk x)

/-- Applying the original Laurent-coordinate consumer after both prescribed
signs returns the literal original coefficient, rather than an unspecified unit. -/
theorem s3bSerreDualTotalIso_original_coefficient (c q : ℕ) (hc : c + 1 = N)
    (hq : q < N + 1) (k : ℤ) (hk : k = (c : ℤ) + q)
    (x : (s3bDualTotalCech R N F hN).X k)
    (b : Fin (resolutionPresentation R N F c).rank) :
    (s3bDualCechLaurentEquiv R N F c q
      ((-1 : R) ^ (c * (c - 1) / 2) •
        s3bDualSheafCechEquiv R N F c q (k - (q : ℤ)) (by omega)
          ((serreCechComponentProjection R N (s3bSerreDualExtended R N F) k ⟨q, hq⟩).hom
            (((s3bSerreDualTotalIso R N F hN).hom.f k).hom x))) b).1 = x.1 (c : ℤ) b := by
  rw [s3bSerreDualTotalIso_exterior_reversal R N F hN c q hc hq k hk x,
    s3bDualColumnActual_laurent]
  rfl

end ArithCoh.SerreLambda
