module

public import RequestProject.SerreLambda.CommonTwistDualTotalColumns
public import RequestProject.SerreLambda.S3BSerreCechDifferential

/-! The concrete all-column common omega-dual Laurent/sheaf-total adapter.
It specializes the accepted dual component construction and keeps its exact
s3bDualColumnSign normalization and original total differentials. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent ArithCoh.TwistGeneration

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (φ : F ⟶ G) (hN : 0 < N)

/-- The actual all-column common dual complex, extended by zero in negative degrees. -/
abbrev commonTwistDualTotalExtended : CochainComplex (space R N).Modules ℤ :=
  (commonTwistDualSheafComplex R N F G φ).extend ComplexShape.embeddingUpNat

/-- Canonical coordinates on the actual sheaf extension, followed by the
original Cech functor. -/
def commonTwistDualTotalComponentEquiv (k : ℤ) (p : Fin (N + 1))
    (hp : 0 ≤ k - (p : ℤ)) :
    serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p ≃ₗ[R]
      actualModuleCochains (commonTwistDualSheafTerm R N F G φ (k - (p : ℤ)).toNat) p.val :=
  (HomologicalComplex.Hom.isoApp ((serreSheafCechFunctor R N).mapIso
    ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f (k - (p : ℤ)).toNat = k - (p : ℤ) from
        Int.toNat_of_nonneg hp))) p.val).toLinearEquiv

/-- Negative sheaf columns of the actual component are actual zero objects. -/
theorem commonTwistDualTotalComponent_isZero (k : ℤ) (p : Fin (N + 1))
    (hp : k - (p : ℤ) < 0) :
    IsZero (serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p) := by
  have hz : IsZero ((commonTwistDualTotalExtended R N F G φ).X (k - (p : ℤ))) := by
    apply (commonTwistDualSheafComplex R N F G φ).isZero_extend_X ComplexShape.embeddingUpNat
    intro m
    change (m : ℤ) ≠ k - (p : ℤ)
    omega
  exact (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) p.val).map_isZero
    ((serreSheafCechFunctor R N).map_isZero hz)

open scoped Classical in
/-- Extract one genuine total component with its original column normalization. -/
def commonTwistDualTotalToComponent (k : ℤ) (p : Fin (N + 1)) :
    (commonTwistDualTotalCech R N F G φ hN).X k →ₗ[R]
      serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p :=
  if hp : 0 ≤ k - (p : ℤ) then
    (commonTwistDualTotalComponentEquiv R N F G φ k p hp).symm.toLinearMap.comp
      ((s3bDualColumnSign N (k - (p : ℤ)).toNat : ℤ) •
        commonTwistDualTotalColumnActual R N F G φ hN (k - (p : ℤ)).toNat p.val k (by omega))
  else 0

open scoped Classical in
/-- Insert one genuine component in its original Laurent column. -/
def commonTwistDualTotalFromComponent (k : ℤ) (p : Fin (N + 1)) :
    serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p →ₗ[R]
      (commonTwistDualTotalCech R N F G φ hN).X k :=
  if hp : 0 ≤ k - (p : ℤ) then
    ((s3bDualColumnSign N (k - (p : ℤ)).toNat : ℤ) •
      commonTwistDualTotalColumnInsert R N F G φ hN (k - (p : ℤ)).toNat p.val k (by omega)).comp
        (commonTwistDualTotalComponentEquiv R N F G φ k p hp).toLinearMap
  else 0

/-- The two prescribed signs cancel in a fixed genuine component. -/
theorem commonTwistDualTotalToFromComponent (k : ℤ) (p : Fin (N + 1))
    (c : serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p) :
    commonTwistDualTotalToComponent R N F G φ hN k p
      (commonTwistDualTotalFromComponent R N F G φ hN k p c) = c := by
  classical
  by_cases hp : 0 ≤ k - (p : ℤ)
  · simp only [commonTwistDualTotalToComponent, commonTwistDualTotalFromComponent, dif_pos hp,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_toLinearMap, map_zsmul,
      smul_smul, Int.units_coe_mul_self, one_smul]
    exact (congrArg (fun z => (commonTwistDualTotalComponentEquiv R N F G φ k p hp).symm z)
      (commonTwistDualTotalColumnActual_insert R N F G φ hN (k - (p : ℤ)).toNat p.val k (by omega)
        ((commonTwistDualTotalComponentEquiv R N F G φ k p hp) c))).trans
      ((commonTwistDualTotalComponentEquiv R N F G φ k p hp).symm_apply_apply c)
  · haveI := (ModuleCat.isZero_iff_subsingleton).mp
      (commonTwistDualTotalComponent_isZero R N F G φ k p (by omega))
    exact Subsingleton.elim _ _

/-- Distinct genuine Cech components occupy distinct original Laurent columns. -/
theorem commonTwistDualTotalToFromComponent_ne (k : ℤ) (p q : Fin (N + 1)) (hpq : p ≠ q)
    (c : serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k q) :
    commonTwistDualTotalToComponent R N F G φ hN k p
      (commonTwistDualTotalFromComponent R N F G φ hN k q c) = 0 := by
  classical
  by_cases hp : 0 ≤ k - (p : ℤ)
  · by_cases hq : 0 ≤ k - (q : ℤ)
    · have hm : (k - (p : ℤ)).toNat ≠ (k - (q : ℤ)).toNat := by
        intro h
        apply hpq
        apply Fin.ext
        omega
      simp only [commonTwistDualTotalToComponent, commonTwistDualTotalFromComponent, dif_pos hp, dif_pos hq,
        LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_toLinearMap, map_zsmul,
        commonTwistDualTotalColumnActual_insert_other R N F G φ hN _ _ _ _ k _ _ hm,
        smul_zero, map_zero]
    · simp only [commonTwistDualTotalFromComponent, dif_neg hq, LinearMap.zero_apply, map_zero]
  · simp only [commonTwistDualTotalToComponent, dif_neg hp, LinearMap.zero_apply]

/-- A reconstructed component has no coefficients in a different original column. -/
theorem commonTwistDualTotalFromComponent_other (k : ℤ) (p : Fin (N + 1)) (j : ℤ)
    (hj : j ≠ k - (p : ℤ))
    (c : serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p) (l : ℕ) :
    (commonTwistDualTotalFromComponent R N F G φ hN k p c).1 j l = 0 := by
  classical
  by_cases hp : 0 ≤ k - (p : ℤ)
  · have hj' : j ≠ ((k - (p : ℤ)).toNat : ℤ) := by omega
    simp only [commonTwistDualTotalFromComponent, dif_pos hp, LinearMap.comp_apply,
      LinearMap.smul_apply]
    change (s3bDualColumnSign N (k - (p : ℤ)).toNat : ℤ) •
      (commonTwistDualTotalColumnInsert R N F G φ hN (k - (p : ℤ)).toNat p.val k
        (by omega) ((commonTwistDualTotalComponentEquiv R N F G φ k p hp) c)).1 j l = 0
    rw [commonTwistDualTotalColumnInsert_other R N F G φ hN _ _ k _ _ j hj' l,
      smul_zero]
  · simp only [commonTwistDualTotalFromComponent, dif_neg hp, LinearMap.zero_apply,
      Submodule.coe_zero, Pi.zero_apply]

/-- Literal insertion after literal extraction recovers every original slot. -/
theorem commonTwistDualTotalColumnInsert_actual_same (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) (l : ℕ) :
    (commonTwistDualTotalColumnInsert R N F G φ hN m q k hk
      (commonTwistDualTotalColumnActual R N F G φ hN m q k hk x)).1 (m : ℤ) l = x.1 (m : ℤ) l := by
  classical
  by_cases hl : l < (commonTwistPresentation R N F G φ m).rank
  · have h := commonTwistDualTotalColumnInsert_same R N F G φ hN m q k hk
      (commonTwistDualTotalColumnActual R N F G φ hN m q k hk x) ⟨l, hl⟩
    rw [commonTwistDualTotalColumnActual_laurent] at h
    exact h
  · have hx : x.1 (m : ℤ) l = 0 := by
      apply (x.2 (m : ℤ) l).2
      change ¬ l < commonTwistRank R N F G φ (-(m : ℤ))
      rwa [commonTwistRank_nat R N F G φ m rfl]
    simp [commonTwistDualTotalColumnInsert, hl, hx]

/-- Projection and reconstruction recover the original, unsigned coefficient. -/
theorem commonTwistDualTotalFromToComponent_same (k : ℤ) (p : Fin (N + 1))
    (hp : 0 ≤ k - (p : ℤ)) (x : (commonTwistDualTotalCech R N F G φ hN).X k) (l : ℕ) :
    (commonTwistDualTotalFromComponent R N F G φ hN k p
      (commonTwistDualTotalToComponent R N F G φ hN k p x)).1 (k - (p : ℤ)) l =
        x.1 (k - (p : ℤ)) l := by
  classical
  have he : ((k - (p : ℤ)).toNat : ℤ) = k - (p : ℤ) := Int.toNat_of_nonneg hp
  simp only [commonTwistDualTotalFromComponent, commonTwistDualTotalToComponent, dif_pos hp,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    map_zsmul, smul_smul, Int.units_coe_mul_self, one_smul]
  simpa only [he] using
    commonTwistDualTotalColumnInsert_actual_same R N F G φ hN (k - (p : ℤ)).toNat p.val k (by omega) x l

/-- Every original all-column cochain is reconstructed from the finite Cech cover. -/
theorem commonTwistDualTotalFromToComponents (k : ℤ) (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    (∑ p : Fin (N + 1), commonTwistDualTotalFromComponent R N F G φ hN k p
      (commonTwistDualTotalToComponent R N F G φ hN k p x)) = x := by
  classical
  apply Subtype.ext
  funext j l
  let e : (commonTwistDualTotalCech R N F G φ hN).X k →ₗ[R]
      (constSys (Fin (N + 1)) R).Cochain :=
    { toFun := fun z => z.1 j l
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change e (∑ p : Fin (N + 1), commonTwistDualTotalFromComponent R N F G φ hN k p
    (commonTwistDualTotalToComponent R N F G φ hN k p x)) = e x
  rw [map_sum]
  change (∑ p : Fin (N + 1), (commonTwistDualTotalFromComponent R N F G φ hN k p
    (commonTwistDualTotalToComponent R N F G φ hN k p x)).1 j l) = x.1 j l
  by_cases hj : 0 ≤ j ∧ 0 ≤ k - j ∧ k - j ≤ (N : ℤ)
  · let p : Fin (N + 1) := ⟨(k - j).toNat, by omega⟩
    have hp : (p : ℤ) = k - j := by
      change ((k - j).toNat : ℤ) = k - j
      exact Int.toNat_of_nonneg hj.2.1
    rw [Finset.sum_eq_single p]
    · have he : j = k - (p : ℤ) := by omega
      rw [he]
      exact commonTwistDualTotalFromToComponent_same R N F G φ hN k p (by omega) x l
    · intro q hq hqp
      exact commonTwistDualTotalFromComponent_other R N F G φ hN k q j (by
        intro he
        apply hqp
        apply Fin.ext
        omega) _ l
    · simp
  · have hx : x.1 j l = 0 := by
      by_cases hneg : j < 0
      · exact commonTwistDualTotal_column_neg R N F G φ hN k j hneg x l
      · exact commonTwistDualTotal_column_outside R N F G φ hN k j x l (by omega)
    rw [hx]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : 0 ≤ k - (p : ℤ)
    · exact commonTwistDualTotalFromComponent_other R N F G φ hN k p j (by omega) _ l
    · simp only [commonTwistDualTotalFromComponent, dif_neg hp, LinearMap.zero_apply,
        Submodule.coe_zero, Pi.zero_apply]

/-- All genuine components, retaining the prescribed signs and every dual column. -/
def commonTwistDualTotalComponentsEquiv (k : ℤ) :
    (commonTwistDualTotalCech R N F G φ hN).X k ≃ₗ[R]
      (∀ p : Fin (N + 1), serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p) where
  toFun x p := commonTwistDualTotalToComponent R N F G φ hN k p x
  invFun c := ∑ p, commonTwistDualTotalFromComponent R N F G φ hN k p (c p)
  left_inv := commonTwistDualTotalFromToComponents R N F G φ hN k
  right_inv c := by
    classical
    funext p
    change commonTwistDualTotalToComponent R N F G φ hN k p
      (∑ q, commonTwistDualTotalFromComponent R N F G φ hN k q (c q)) = c p
    rw [map_sum, Finset.sum_eq_single p]
    · exact commonTwistDualTotalToFromComponent R N F G φ hN k p (c p)
    · intro q hq hqp
      exact commonTwistDualTotalToFromComponent_ne R N F G φ hN k p q hqp.symm (c q)
    · simp
  map_add' x y := by
    funext p
    exact map_add (commonTwistDualTotalToComponent R N F G φ hN k p) x y
  map_smul' r x := by
    funext p
    exact map_smul (commonTwistDualTotalToComponent R N F G φ hN k p) r x

/-- Degreewise identification with Mathlib's genuine total of the actual dual sheaf complex. -/
def commonTwistDualTotalEquiv (k : ℤ) :
    (commonTwistDualTotalCech R N F G φ hN).X k ≃ₗ[R]
      (serreCechTotal R N (commonTwistDualTotalExtended R N F G φ)).X k :=
  (commonTwistDualTotalComponentsEquiv R N F G φ hN k).trans
    (serreCechTotalComponentsEquiv R N (commonTwistDualTotalExtended R N F G φ) k).symm

/-- In the actual total coordinate, the comparison is exactly the prescribed column map. -/
theorem commonTwistDualTotalEquiv_projection (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    (serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) k p).hom
      (commonTwistDualTotalEquiv R N F G φ hN k x) = commonTwistDualTotalToComponent R N F G φ hN k p x := by
  exact congrFun (LinearEquiv.apply_symm_apply
    (serreCechTotalComponentsEquiv R N (commonTwistDualTotalExtended R N F G φ) k)
    (commonTwistDualTotalComponentsEquiv R N F G φ hN k x)) p

end ArithCoh.SerreLambda

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (φ : F ⟶ G) (hN : 0 < N)

/-- The original Cech step on actual cochains of a dual term. -/
def commonTwistDualTotalCechDifferential (m q : ℕ) :
    actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q →ₗ[R]
      actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) (q + 1) :=
  concentratedDifferential
    (baseCechSystem (baseAction (pnBase R N) (commonTwistDualSheafTerm R N F G φ m)) (pnSys R N))
    (q + 1)

/-- The unchanged dual-column coefficients intertwine the actual Cech step. -/
theorem commonTwistDualTotalCechLaurentEquiv_cech (m q : ℕ)
    (c : actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q)
    (b : Fin (commonTwistPresentation R N F G φ m).rank) :
    (commonTwistDualTotalCechLaurentEquiv R N F G φ m (q + 1)
      (commonTwistDualTotalCechDifferential R N F G φ m q c) b).1 =
      (constSys (Fin (N + 1)) R).d (commonTwistDualTotalCechLaurentEquiv R N F G φ m q c b).1 :=
  twistSumCechLaurentEquiv_d
    (fun _ : Fin (commonTwistPresentation R N F G φ m).rank => commonTwistDualSheafDegree R N F G φ m) q c b

/-- In positive Cech and positive sheaf degrees both actual differential terms occur. -/
theorem commonTwistDualTotalColumnActual_d_succ_succ (m q : ℕ) (k : ℤ)
    (hk : k = (m : ℤ) + q + 1) (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalColumnActual R N F G φ hN (m + 1) (q + 1) (k + 1) (by omega)
      (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) =
      commonTwistDualTotalCechDifferential R N F G φ (m + 1) q
        (commonTwistDualTotalColumnActual R N F G φ hN (m + 1) q k (by omega) x) +
      (((N : ℤ) - k).negOnePow : ℤ) •
        moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) (q + 1)
          (commonTwistDualTotalColumnActual R N F G φ hN m (q + 1) k (by omega) x) := by
  apply (commonTwistDualTotalCechLaurentEquiv R N F G φ (m + 1) (q + 1)).injective
  rw [commonTwistDualTotalColumnActual_laurent, map_add, map_zsmul]
  funext b
  apply Subtype.ext
  change _ = _ + _ • _
  rw [commonTwistDualTotalCechLaurentEquiv_cech, commonTwistDualTotalCechLaurentEquiv_differential,
    commonTwistDualTotalColumnActual_laurent, commonTwistDualTotalColumnActual_laurent]
  exact commonTwistDualTotal_d_column_succ R N F G φ hN m k x b

/-- The initial sheaf column has only the original Cech differential. -/
theorem commonTwistDualTotalColumnActual_d_zero_succ (q : ℕ) (k : ℤ) (hk : k = q)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalColumnActual R N F G φ hN 0 (q + 1) (k + 1) (by omega)
      (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) =
      commonTwistDualTotalCechDifferential R N F G φ 0 q
        (commonTwistDualTotalColumnActual R N F G φ hN 0 q k (by omega) x) := by
  apply (commonTwistDualTotalCechLaurentEquiv R N F G φ 0 (q + 1)).injective
  rw [commonTwistDualTotalColumnActual_laurent]
  funext b
  apply Subtype.ext
  rw [commonTwistDualTotalCechLaurentEquiv_cech, commonTwistDualTotalColumnActual_laurent]
  exact commonTwistDualTotal_d_column_zero R N F G φ hN k x b

/-- The initial Cech degree has only the original signed sheaf differential. -/
theorem commonTwistDualTotalColumnActual_d_succ_zero (m : ℕ) (k : ℤ) (hk : k = m)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalColumnActual R N F G φ hN (m + 1) 0 (k + 1) (by omega)
      (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) =
      (((N : ℤ) - k).negOnePow : ℤ) •
        moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) 0
          (commonTwistDualTotalColumnActual R N F G φ hN m 0 k (by omega) x) := by
  apply (commonTwistDualTotalCechLaurentEquiv R N F G φ (m + 1) 0).injective
  rw [commonTwistDualTotalColumnActual_laurent, map_zsmul]
  funext b
  apply Subtype.ext
  change _ = _ • _
  rw [commonTwistDualTotalCechLaurentEquiv_differential, commonTwistDualTotalColumnActual_laurent]
  have hd := commonTwistDualTotal_d_column_succ R N F G φ hN m k x b
  rw [commonTwistDualTotal_column_outside R N F G φ hN k ((m + 1 : ℕ) : ℤ) x b
    (Or.inl (by omega)), map_zero, zero_add] at hd
  exact hd

/-- The bottom-left component receives no differential. -/
theorem commonTwistDualTotalColumnActual_d_zero_zero (k : ℤ) (hk : k + 1 = 0)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalColumnActual R N F G φ hN 0 0 (k + 1) (by omega)
      (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) = 0 := by
  apply (commonTwistDualTotalCechLaurentEquiv R N F G φ 0 0).injective
  rw [commonTwistDualTotalColumnActual_laurent, map_zero]
  funext b
  apply Subtype.ext
  have hd := commonTwistDualTotal_d_column_zero R N F G φ hN k x b
  rw [commonTwistDualTotal_column_outside R N F G φ hN k 0 x b (Or.inl (by omega)), map_zero] at hd
  exact hd

/-- The actual horizontal coefficient satisfies exactly the required normalization. -/
theorem commonTwistDualTotalColumnSign_actual_coefficient (m q : ℕ) (k : ℤ)
    (hk : k = (m : ℤ) + q) :
    (s3bDualColumnSign N (m + 1) : ℤ) * (((N : ℤ) - k).negOnePow : ℤ) =
      ((q : ℤ).negOnePow : ℤ) * (s3bDualColumnSign N m : ℤ) := by
  subst k
  exact congrArg (fun u : ℤˣ => (u : ℤ)) (s3bDualColumnSign_totalCoefficient N m q)

end ArithCoh.SerreLambda


namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (φ : F ⟶ G) (hN : 0 < N)

/-- Cech coordinates of a specified retained natural sheaf column. -/
def commonTwistDualTotalSheafCechEquiv (m q : ℕ) (j : ℤ) (hj : (m : ℤ) = j) :
    actualModuleCochains ((commonTwistDualTotalExtended R N F G φ).X j) q ≃ₗ[R]
      actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q :=
  (HomologicalComplex.Hom.isoApp ((serreSheafCechFunctor R N).mapIso
    ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat hj)) q).toLinearEquiv

/-- The extension transport is a map of the original Cech complexes. -/
theorem commonTwistDualTotalSheafCechEquiv_cech (m q : ℕ) (j : ℤ) (hj : (m : ℤ) = j)
    (x : actualModuleCochains ((commonTwistDualTotalExtended R N F G φ).X j) q) :
    commonTwistDualTotalSheafCechEquiv R N F G φ m (q + 1) j hj
      (concentratedDifferential (baseCechSystem
        (baseAction (pnBase R N) ((commonTwistDualTotalExtended R N F G φ).X j)) (pnSys R N)) (q + 1) x) =
      commonTwistDualTotalCechDifferential R N F G φ m q (commonTwistDualTotalSheafCechEquiv R N F G φ m q j hj x) := by
  exact moduleCechLinearMap_d
    ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat hj).hom q x

/-- The extension transport keeps exactly the original sheaf differential. -/
theorem commonTwistDualTotalSheafCechEquiv_sheaf (m q : ℕ) (j j' : ℤ)
    (hj : (m : ℤ) = j) (hj' : ((m + 1 : ℕ) : ℤ) = j')
    (x : actualModuleCochains ((commonTwistDualTotalExtended R N F G φ).X j) q) :
    commonTwistDualTotalSheafCechEquiv R N F G φ (m + 1) q j' hj'
      (moduleCechLinearMap ((commonTwistDualTotalExtended R N F G φ).d j j') q x) =
      moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) q
        (commonTwistDualTotalSheafCechEquiv R N F G φ m q j hj x) := by
  have hd : (commonTwistDualTotalExtended R N F G φ).d j j' ≫
      ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat hj').hom =
    ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat hj).hom ≫
      commonTwistDualSheafDifferential R N F G φ m := by
    rw [HomologicalComplex.extend_d_eq _ _ hj hj', commonTwistDualSheafComplex_d]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change moduleCechLinearMap
      ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat hj').hom q
      (moduleCechLinearMap ((commonTwistDualTotalExtended R N F G φ).d j j') q x) =
    moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) q
      (moduleCechLinearMap
        ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat hj).hom q x)
  have h := congrArg (fun f => moduleCechLinearMap f q) hd
  dsimp only at h
  rw [← moduleCechLinearMap_comp, ← moduleCechLinearMap_comp] at h
  exact congrArg (fun f => f x) h

/-- Equal integer descriptions of a fixed original column give identical maps. -/
theorem commonTwistDualTotalSheafCechEquiv_transport (m q : ℕ) (j j' : ℤ)
    (hj : (m : ℤ) = j) (hj' : (m : ℤ) = j')
    (x : actualModuleCochains ((commonTwistDualTotalExtended R N F G φ).X j) q) :
    commonTwistDualTotalSheafCechEquiv R N F G φ m q j' hj'
      ((eqToHom (congrArg (fun a : ℤ =>
        ((serreSheafCechFunctor R N).obj ((commonTwistDualTotalExtended R N F G φ).X a)).X q)
        (hj.symm.trans hj'))).hom x) =
    commonTwistDualTotalSheafCechEquiv R N F G φ m q j hj x := by
  subst j
  subst j'
  rfl

/-- The concrete retained column identifies the prescribed component projection. -/
theorem commonTwistDualTotalSheafCechEquiv_toComponent (m : ℕ) (k : ℤ) (p : Fin (N + 1))
    (hk : k = (m : ℤ) + p) (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalSheafCechEquiv R N F G φ m p.val (k - (p : ℤ)) (by omega)
      (commonTwistDualTotalToComponent R N F G φ hN k p x) =
    (s3bDualColumnSign N m : ℤ) •
      commonTwistDualTotalColumnActual R N F G φ hN m p.val k hk x := by
  classical
  have hp : 0 ≤ k - (p : ℤ) := by omega
  have hm : (k - (p : ℤ)).toNat = m := by omega
  subst m
  simp only [commonTwistDualTotalToComponent, dif_pos hp, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap]
  exact (commonTwistDualTotalComponentEquiv R N F G φ k p hp).apply_symm_apply _

/-- Original sheaf differential in canonical retained component coordinates. -/
theorem commonTwistDualTotalSheafCechEquiv_component_sheaf (m : ℕ) (k : ℤ) (p : Fin (N + 1))
    (hk : k = (m : ℤ) + p)
    (x : serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p) :
    commonTwistDualTotalSheafCechEquiv R N F G φ (m + 1) p.val ((k + 1) - (p : ℤ)) (by omega)
      ((serreCechComponentSheafDifferential R N (commonTwistDualTotalExtended R N F G φ) k p).hom x) =
    moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) p.val
      (commonTwistDualTotalSheafCechEquiv R N F G φ m p.val (k - (p : ℤ)) (by omega) x) :=
  commonTwistDualTotalSheafCechEquiv_sheaf R N F G φ m p.val _ _ (by omega) (by omega) x

/-- Original Cech differential in canonical retained component coordinates. -/
theorem commonTwistDualTotalSheafCechEquiv_component_cech (m : ℕ) (k : ℤ)
    (p q : Fin (N + 1)) (hk : k = (m : ℤ) + p) (hpq : p.val + 1 = q.val)
    (x : serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) k p) :
    commonTwistDualTotalSheafCechEquiv R N F G φ m q.val ((k + 1) - (q : ℤ)) (by omega)
      ((serreCechComponentCechBlock R N (commonTwistDualTotalExtended R N F G φ) k p q).hom x) =
    (((serreSheafCechFunctor R N).obj (commonTwistDualSheafTerm R N F G φ m)).d p.val q.val).hom
      (commonTwistDualTotalSheafCechEquiv R N F G φ m p.val (k - (p : ℤ)) (by omega) x) := by
  rw [serreCechComponentCechBlock_next R N _ k p q (by omega)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  have ht := commonTwistDualTotalSheafCechEquiv_transport R N F G φ m q.val
    (k - (p : ℤ)) ((k + 1) - (q : ℤ)) (by omega) (by omega)
    ((((serreSheafCechFunctor R N).obj ((commonTwistDualTotalExtended R N F G φ).X
      (k - (p : ℤ)))).d p.val q.val).hom x)
  apply ht.trans
  have h := (((serreSheafCechFunctor R N).map
    ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat
      (show (m : ℤ) = k - (p : ℤ) from by omega)).hom).comm p.val q.val)
  exact congrArg (fun f => f.hom x) h.symm

/-- The adjacent natural-degree Cech arrow is the original concentrated differential. -/
theorem commonTwistDualTotalSheafCech_d (m q : ℕ) :
    (((serreSheafCechFunctor R N).obj (commonTwistDualSheafTerm R N F G φ m)).d q (q + 1)).hom =
      commonTwistDualTotalCechDifferential R N F G φ m q := by
  change ((systemCechComplex
    (baseCechSystem (baseAction (pnBase R N) (commonTwistDualSheafTerm R N F G φ m)) (pnSys R N))).d
      q (q + 1)).hom = _
  unfold systemCechComplex
  rw [CochainComplex.of_d]
  rfl

/-- The actual Cech part of the total, applied to the prescribed comparison coordinates. -/
def commonTwistDualTotalCechContribution (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) (k + 1) p :=
  ∑ q : Fin (N + 1),
    (serreCechComponentCechBlock R N (commonTwistDualTotalExtended R N F G φ) k q p).hom
      (commonTwistDualTotalToComponent R N F G φ hN k q x)

/-- There is no Cech contribution to degree zero. -/
theorem commonTwistDualTotalCechContribution_zero (k : ℤ) (hp : 0 < N + 1)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalCechContribution R N F G φ hN k ⟨0, hp⟩ x = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  rw [serreCechComponentCechBlock_eq_zero R N _ k q ⟨0, hp⟩ (by simp; omega)]
  rfl

/-- The sole Cech contribution is the original Cech arrow with the unchanged column sign. -/
theorem commonTwistDualTotalCechContribution_succ (m q : ℕ) (k : ℤ)
    (hk : k = (m : ℤ) + q) (hp : q + 1 < N + 1)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalSheafCechEquiv R N F G φ m (q + 1) ((k + 1) - ((q + 1 : ℕ) : ℤ)) (by omega)
      (commonTwistDualTotalCechContribution R N F G φ hN k ⟨q + 1, hp⟩ x) =
    (s3bDualColumnSign N m : ℤ) • commonTwistDualTotalCechDifferential R N F G φ m q
      (commonTwistDualTotalColumnActual R N F G φ hN m q k hk x) := by
  classical
  let p : Fin (N + 1) := ⟨q, by omega⟩
  have hsum : commonTwistDualTotalCechContribution R N F G φ hN k ⟨q + 1, hp⟩ x =
      (serreCechComponentCechBlock R N (commonTwistDualTotalExtended R N F G φ) k p ⟨q + 1, hp⟩).hom
        (commonTwistDualTotalToComponent R N F G φ hN k p x) := by
    unfold commonTwistDualTotalCechContribution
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
  rw [hsum, commonTwistDualTotalSheafCechEquiv_component_cech R N F G φ m k p ⟨q + 1, hp⟩ hk rfl,
    commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN m k p hk x,
    commonTwistDualTotalSheafCech_d, map_zsmul]
  rfl

/-- The negative source column has no sheaf contribution into the initial retained column. -/
theorem commonTwistDualTotalSheafContribution_initial (k : ℤ) (p : Fin (N + 1))
    (hk : k + 1 = (p : ℤ)) (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    (serreCechComponentSheafDifferential R N (commonTwistDualTotalExtended R N F G φ) k p).hom
      (commonTwistDualTotalToComponent R N F G φ hN k p x) = 0 := by
  haveI := (ModuleCat.isZero_iff_subsingleton).mp
    (commonTwistDualTotalComponent_isZero R N F G φ k p (by omega))
  rw [show commonTwistDualTotalToComponent R N F G φ hN k p x = 0 from Subsingleton.elim _ _, map_zero]

end ArithCoh.SerreLambda


namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (φ : F ⟶ G) (hN : 0 < N)

/-- The exact two-term equation in a genuine component of the original total. -/
def commonTwistDualTotalComponentEquation (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) : Prop :=
    commonTwistDualTotalToComponent R N F G φ hN (k + 1) p
      (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) =
    commonTwistDualTotalCechContribution R N F G φ hN k p x +
      (((p : ℤ).negOnePow : ℤ)) •
        (serreCechComponentSheafDifferential R N (commonTwistDualTotalExtended R N F G φ) k p).hom
          (commonTwistDualTotalToComponent R N F G φ hN k p x)

/-- The bottom-left component has neither incoming differential. -/
theorem commonTwistDualTotalComponentEquation_zero_zero (k : ℤ) (hk : k + 1 = 0)
    (hp : 0 < N + 1) (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalComponentEquation R N F G φ hN k ⟨0, hp⟩ x := by
  unfold commonTwistDualTotalComponentEquation
  apply (commonTwistDualTotalSheafCechEquiv R N F G φ 0 0 ((k + 1) - 0) (by omega)).injective
  have hproj :
      commonTwistDualTotalSheafCechEquiv R N F G φ 0 0 ((k + 1) - 0) (by omega)
        (commonTwistDualTotalToComponent R N F G φ hN (k + 1) ⟨0, hp⟩
          (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x)) =
      (s3bDualColumnSign N 0 : ℤ) •
        commonTwistDualTotalColumnActual R N F G φ hN 0 0 (k + 1) (by omega)
          (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) :=
    commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN 0 (k + 1) ⟨0, hp⟩
      (by simpa using hk) _
  refine hproj.trans ?_
  calc
    _ = 0 := (congrArg (fun z => (s3bDualColumnSign N 0 : ℤ) • z)
      (commonTwistDualTotalColumnActual_d_zero_zero R N F G φ hN k hk x)).trans (smul_zero _)
    _ = _ := by
      rw [commonTwistDualTotalCechContribution_zero,
        commonTwistDualTotalSheafContribution_initial R N F G φ hN k ⟨0, hp⟩ hk x,
        smul_zero, zero_add, map_zero]

/-- The initial sheaf column carries only the original Cech step. -/
theorem commonTwistDualTotalComponentEquation_zero_succ (q : ℕ) (k : ℤ) (hk : k = q)
    (hp : q + 1 < N + 1) (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalComponentEquation R N F G φ hN k ⟨q + 1, hp⟩ x := by
  unfold commonTwistDualTotalComponentEquation
  apply (commonTwistDualTotalSheafCechEquiv R N F G φ 0 (q + 1)
    ((k + 1) - ((q + 1 : ℕ) : ℤ)) (by omega)).injective
  have htarget : k + 1 = (0 : ℤ) + ((q + 1 : ℕ) : ℤ) := by omega
  rw [commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN 0 (k + 1) ⟨q + 1, hp⟩ htarget,
    map_add, map_zsmul,
    commonTwistDualTotalSheafContribution_initial R N F G φ hN k ⟨q + 1, hp⟩ (by change k + 1 = ((q + 1 : ℕ) : ℤ); omega) x,
    map_zero, smul_zero, add_zero,
    commonTwistDualTotalColumnActual_d_zero_succ R N F G φ hN q k hk,
    commonTwistDualTotalCechContribution_succ R N F G φ hN 0 q k (by simpa using hk) hp x]

/-- The initial Cech degree carries only the normalized original sheaf step. -/
theorem commonTwistDualTotalComponentEquation_succ_zero (m : ℕ) (k : ℤ) (hk : k = m)
    (hp : 0 < N + 1) (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalComponentEquation R N F G φ hN k ⟨0, hp⟩ x := by
  unfold commonTwistDualTotalComponentEquation
  apply (commonTwistDualTotalSheafCechEquiv R N F G φ (m + 1) 0 ((k + 1) - 0) (by omega)).injective
  have htarget : k + 1 = ((m + 1 : ℕ) : ℤ) + (0 : ℤ) := by omega
  have hsource : k = (m : ℤ) + (0 : ℤ) := by omega
  have hproj :
      commonTwistDualTotalSheafCechEquiv R N F G φ (m + 1) 0 ((k + 1) - 0) (by omega)
        (commonTwistDualTotalToComponent R N F G φ hN (k + 1) ⟨0, hp⟩
          (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x)) =
      (s3bDualColumnSign N (m + 1) : ℤ) •
        commonTwistDualTotalColumnActual R N F G φ hN (m + 1) 0 (k + 1) htarget
          (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) :=
    commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN (m + 1) (k + 1) ⟨0, hp⟩ htarget _
  have hrow :
      commonTwistDualTotalSheafCechEquiv R N F G φ (m + 1) 0 ((k + 1) - 0) (by omega)
        ((serreCechComponentSheafDifferential R N (commonTwistDualTotalExtended R N F G φ) k ⟨0, hp⟩).hom
          (commonTwistDualTotalToComponent R N F G φ hN k ⟨0, hp⟩ x)) =
      moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) 0
        (commonTwistDualTotalSheafCechEquiv R N F G φ m 0 (k - 0) (by omega)
          (commonTwistDualTotalToComponent R N F G φ hN k ⟨0, hp⟩ x)) :=
    commonTwistDualTotalSheafCechEquiv_component_sheaf R N F G φ m k ⟨0, hp⟩ hsource _
  have hproj' :
      commonTwistDualTotalSheafCechEquiv R N F G φ m 0 (k - 0) (by omega)
        (commonTwistDualTotalToComponent R N F G φ hN k ⟨0, hp⟩ x) =
      (s3bDualColumnSign N m : ℤ) • commonTwistDualTotalColumnActual R N F G φ hN m 0 k hsource x :=
    commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN m k ⟨0, hp⟩ hsource x
  have hrow' :
      commonTwistDualTotalSheafCechEquiv R N F G φ (m + 1) 0 ((k + 1) - 0) (by omega)
        ((serreCechComponentSheafDifferential R N (commonTwistDualTotalExtended R N F G φ) k ⟨0, hp⟩).hom
          (commonTwistDualTotalToComponent R N F G φ hN k ⟨0, hp⟩ x)) =
      (s3bDualColumnSign N m : ℤ) •
        moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) 0
          (commonTwistDualTotalColumnActual R N F G φ hN m 0 k hsource x) :=
    hrow.trans ((congrArg (moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) 0)
      hproj').trans (map_zsmul _ _ _))
  refine hproj.trans ?_
  rw [map_add, map_zsmul, commonTwistDualTotalCechContribution_zero, map_zero, zero_add]
  calc
    _ = (s3bDualColumnSign N (m + 1) : ℤ) •
        ((((N : ℤ) - k).negOnePow : ℤ) •
          moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) 0
            (commonTwistDualTotalColumnActual R N F G φ hN m 0 k hsource x)) :=
      congrArg (fun z => (s3bDualColumnSign N (m + 1) : ℤ) • z)
        (commonTwistDualTotalColumnActual_d_succ_zero R N F G φ hN m k hk x)
    _ = ((0 : ℤ).negOnePow : ℤ) •
        ((s3bDualColumnSign N m : ℤ) •
          moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) 0
            (commonTwistDualTotalColumnActual R N F G φ hN m 0 k hsource x)) := by
      rw [smul_smul, smul_smul]
      exact congrArg (fun a : ℤ => a •
        moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) 0
          (commonTwistDualTotalColumnActual R N F G φ hN m 0 k hsource x))
        (commonTwistDualTotalColumnSign_actual_coefficient N m 0 k hsource)
    _ = _ := congrArg (fun z => ((0 : ℤ).negOnePow : ℤ) • z) hrow'.symm

/-- In both positive degrees the literal column recurrence gives exactly the two original steps. -/
theorem commonTwistDualTotalComponentEquation_succ_succ (m q : ℕ) (k : ℤ)
    (hk : k = (m : ℤ) + q + 1) (hp : q + 1 < N + 1)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalComponentEquation R N F G φ hN k ⟨q + 1, hp⟩ x := by
  unfold commonTwistDualTotalComponentEquation
  apply (commonTwistDualTotalSheafCechEquiv R N F G φ (m + 1) (q + 1)
    ((k + 1) - ((q + 1 : ℕ) : ℤ)) (by omega)).injective
  have htarget : k + 1 = ((m + 1 : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ) := by omega
  have hsource : k = (m : ℤ) + ((q + 1 : ℕ) : ℤ) := by omega
  have hcech : k = ((m + 1 : ℕ) : ℤ) + (q : ℤ) := by omega
  rw [commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN (m + 1) (k + 1) ⟨q + 1, hp⟩ htarget,
    map_add, map_zsmul,
    commonTwistDualTotalSheafCechEquiv_component_sheaf R N F G φ m k ⟨q + 1, hp⟩ hsource,
    commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN m k ⟨q + 1, hp⟩ hsource x,
    map_zsmul, commonTwistDualTotalColumnActual_d_succ_succ R N F G φ hN m q k hk,
    commonTwistDualTotalCechContribution_succ R N F G φ hN (m + 1) q k hcech hp x,
    smul_add, smul_smul, smul_smul,
    commonTwistDualTotalColumnSign_actual_coefficient N m (q + 1) k hsource]

/-- Each prescribed genuine component intertwines both original differential terms. -/
theorem commonTwistDualTotalToComponent_comm (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalToComponent R N F G φ hN (k + 1) p
      (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) =
    commonTwistDualTotalCechContribution R N F G φ hN k p x +
      (((p : ℤ).negOnePow : ℤ)) •
        (serreCechComponentSheafDifferential R N (commonTwistDualTotalExtended R N F G φ) k p).hom
          (commonTwistDualTotalToComponent R N F G φ hN k p x) := by
  change commonTwistDualTotalComponentEquation R N F G φ hN k p x
  by_cases hm : 0 ≤ (k + 1) - (p : ℤ)
  · obtain ⟨m, hmk⟩ : ∃ m : ℕ, k + 1 = (m : ℤ) + (p : ℤ) :=
      ⟨((k + 1) - (p : ℤ)).toNat, by omega⟩
    rcases p with ⟨q, hq⟩
    change k + 1 = (m : ℤ) + (q : ℤ) at hmk
    cases m with
    | zero =>
        cases q with
        | zero => exact commonTwistDualTotalComponentEquation_zero_zero R N F G φ hN k (by omega) hq x
        | succ q => exact commonTwistDualTotalComponentEquation_zero_succ R N F G φ hN q k (by omega) hq x
    | succ m =>
        cases q with
        | zero => exact commonTwistDualTotalComponentEquation_succ_zero R N F G φ hN m k (by omega) hq x
        | succ q => exact commonTwistDualTotalComponentEquation_succ_succ R N F G φ hN m q k (by omega) hq x
  · unfold commonTwistDualTotalComponentEquation
    haveI := (ModuleCat.isZero_iff_subsingleton).mp
      (commonTwistDualTotalComponent_isZero R N F G φ (k + 1) p (by omega))
    exact Subsingleton.elim _ _

/-- The degreewise comparison commutes with the genuine total differential. -/
theorem commonTwistDualTotalEquiv_comm (k : ℤ)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalEquiv R N F G φ hN (k + 1)
      (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x) =
    ((serreCechTotal R N (commonTwistDualTotalExtended R N F G φ)).d k (k + 1)).hom
      (commonTwistDualTotalEquiv R N F G φ hN k x) := by
  apply (serreCechTotalComponentsEquiv R N (commonTwistDualTotalExtended R N F G φ) (k + 1)).injective
  funext p
  change (serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) (k + 1) p).hom _ =
    (serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) (k + 1) p).hom _
  rw [commonTwistDualTotalEquiv_projection]
  have hd := congrArg (fun f : (serreCechTotal R N (commonTwistDualTotalExtended R N F G φ)).X k ⟶
    serreCechComponent R N (commonTwistDualTotalExtended R N F G φ) (k + 1) p =>
      f.hom (commonTwistDualTotalEquiv R N F G φ hN k x))
    (serreCechTotal_d_projection R N (commonTwistDualTotalExtended R N F G φ) k p)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_sum,
    ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Units.smul_def] at hd
  rw [hd]
  refine (commonTwistDualTotalToComponent_comm R N F G φ hN k p x).trans ?_
  apply congrArg₂ (· + ·)
  · unfold commonTwistDualTotalCechContribution
    apply Finset.sum_congr rfl
    intro q hq
    exact congrArg (serreCechComponentCechBlock R N (commonTwistDualTotalExtended R N F G φ) k q p).hom
      (commonTwistDualTotalEquiv_projection R N F G φ hN k q x).symm
  · exact congrArg
      (fun z => (((p : ℤ).negOnePow : ℤ)) •
        (serreCechComponentSheafDifferential R N (commonTwistDualTotalExtended R N F G φ) k p).hom z)
      (commonTwistDualTotalEquiv_projection R N F G φ hN k p x).symm

/-- The actual all-column comparison, with the prescribed original column normalization. -/
def commonTwistDualTotalIso :
    commonTwistDualTotalCech R N F G φ hN ≅ serreCechTotal R N (commonTwistDualTotalExtended R N F G φ) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun k => (commonTwistDualTotalEquiv R N F G φ hN k).toModuleIso) ?_
  intro k l hkl
  have hl : l = k + 1 := hkl.symm
  subst l
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (commonTwistDualTotalEquiv_comm R N F G φ hN k x).symm

/-- The chain comparison retains exactly the prescribed sign in every original column. -/
theorem commonTwistDualTotalIso_normalization (m q : ℕ) (hq : q < N + 1)
    (k : ℤ) (hk : k = (m : ℤ) + q) (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalSheafCechEquiv R N F G φ m q (k - (q : ℤ)) (by omega)
      ((serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) k ⟨q, hq⟩).hom
        (((commonTwistDualTotalIso R N F G φ hN).hom.f k).hom x)) =
    (s3bDualColumnSign N m : ℤ) • commonTwistDualTotalColumnActual R N F G φ hN m q k hk x := by
  change commonTwistDualTotalSheafCechEquiv R N F G φ m q (k - (q : ℤ)) _
    ((serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) k ⟨q, hq⟩).hom
      (commonTwistDualTotalEquiv R N F G φ hN k x)) = _
  rw [commonTwistDualTotalEquiv_projection]
  exact commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN m k ⟨q, hq⟩ hk x


end ArithCoh.SerreLambda
