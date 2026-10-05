module

public import RequestProject.SerreLambda.CommonTwistTotalDifferential

/-! The actual primal Laurent/sheaf-Cech total isomorphism. Both original
differentials are retained; the forced (-1)^(sheaf degree * Cech degree)
conjugation is proved on the two actual blocks, including Cech degree zero. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

/-- The vertical sign recurrence in the actual integer scalar action. -/
theorem commonTwistTotalPrimalSign_vertical_cast (m q : ℕ) :
    (commonTwistTotalPrimalSign (-(m : ℤ)) ((q + 1 : ℕ) : ℤ) : ℤ) *
        (((-(m : ℤ)).negOnePow : ℤ)) =
      (commonTwistTotalPrimalSign (-(m : ℤ)) (q : ℤ) : ℤ) := by
  simpa only [Nat.cast_add, Nat.cast_one, Units.val_mul] using
    congrArg (fun u : ℤˣ => (u : ℤ))
      (commonTwistTotalPrimalSign_vertical (-(m : ℤ)) (q : ℤ))

/-- The unsigned incoming sheaf map acquires exactly the Cech total sign. -/
theorem commonTwistTotalPrimalSign_horizontal_cast (m : ℕ) (p : ℤ) :
    (commonTwistTotalPrimalSign (-(m : ℤ)) p : ℤ) =
      (p.negOnePow : ℤ) *
        (commonTwistTotalPrimalSign (-((m + 1 : ℕ) : ℤ)) p : ℤ) := by
  have h := commonTwistTotalPrimalSign_horizontal (-((m + 1 : ℕ) : ℤ)) p
  rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega] at h
  exact congrArg (fun u : ℤˣ => (u : ℤ)) h

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

/-- The genuine Cech contribution applied to the fixed component coordinates. -/
def commonTwistTotalCechContribution (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) (k + 1) p :=
  ∑ q : Fin (N + 1),
    (serreCechComponentCechBlock R N (commonTwistTotalSheafComplex R N F G f) k q p).hom
      (commonTwistTotalToComponent R N F G f hN k q x)

/-- There is no Cech contribution into degree zero. -/
theorem commonTwistTotalCechContribution_zero (k : ℤ) (hp : 0 < N + 1)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistTotalCechContribution R N F G f hN k ⟨0, hp⟩ x = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  rw [serreCechComponentCechBlock_eq_zero R N _ k q ⟨0, hp⟩ (by simp; omega)]
  rfl

/-- The sole Cech contribution carries the source component's prescribed sign. -/
theorem commonTwistTotalCechContribution_succ (m q : ℕ) (k : ℤ)
    (hk : k + m = q) (hp : q + 1 < N + 1)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistTotalSheafCechEquiv R N F G f m (q + 1)
      ((k + 1) - ((q + 1 : ℕ) : ℤ)) (by omega)
      (commonTwistTotalCechContribution R N F G f hN k ⟨q + 1, hp⟩ x) =
      (commonTwistTotalPrimalSign (-(m : ℤ)) (q : ℤ) : ℤ) •
        commonTwistTotalCechDifferential R N F G f m q
          (commonTwistColumnActual R N F G f hN m q k hk x) := by
  classical
  let p : Fin (N + 1) := ⟨q, by omega⟩
  have hsum : commonTwistTotalCechContribution R N F G f hN k ⟨q + 1, hp⟩ x =
      (serreCechComponentCechBlock R N (commonTwistTotalSheafComplex R N F G f)
        k p ⟨q + 1, hp⟩).hom
          (commonTwistTotalToComponent R N F G f hN k p x) := by
    unfold commonTwistTotalCechContribution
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
  rw [hsum, commonTwistTotalSheafCechEquiv_component_cech R N F G f m k p
      ⟨q + 1, hp⟩ hk rfl,
    commonTwistTotalSheafCechEquiv_toComponent R N F G f hN m k p hk x,
    commonTwistTotalSheafCech_d, map_zsmul]
  rfl

/-- The actual two-block equation in one target Cech component. -/
def commonTwistTotalComponentEquation (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistTotalCech R N F G f hN).X k) : Prop :=
    commonTwistTotalToComponent R N F G f hN (k + 1) p
      (((commonTwistTotalCech R N F G f hN).d k (k + 1)).hom x) =
      commonTwistTotalCechContribution R N F G f hN k p x +
        (((p : ℤ).negOnePow : ℤ)) •
          (serreCechComponentSheafDifferential R N (commonTwistTotalSheafComplex R N F G f)
            k p).hom (commonTwistTotalToComponent R N F G f hN k p x)

/-- The actual incoming sheaf boundary remains in Cech degree zero. -/
theorem commonTwistTotalComponentEquation_zero (m : ℕ) (k : ℤ) (hk : k + 1 + m = 0)
    (hp : 0 < N + 1) (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistTotalComponentEquation R N F G f hN k ⟨0, hp⟩ x := by
  unfold commonTwistTotalComponentEquation
  apply (commonTwistTotalSheafCechEquiv R N F G f m 0 ((k + 1) - 0) (by omega)).injective
  have hproj :
      commonTwistTotalSheafCechEquiv R N F G f m 0 ((k + 1) - 0) (by omega)
        (commonTwistTotalToComponent R N F G f hN (k + 1) ⟨0, hp⟩
          (((commonTwistTotalCech R N F G f hN).d k (k + 1)).hom x)) =
      (commonTwistTotalPrimalSign (-(m : ℤ)) 0 : ℤ) •
        commonTwistColumnActual R N F G f hN m 0 (k + 1) hk
          (((commonTwistTotalCech R N F G f hN).d k (k + 1)).hom x) :=
    commonTwistTotalSheafCechEquiv_toComponent R N F G f hN m (k + 1) ⟨0, hp⟩ hk _
  have hrow :
      commonTwistTotalSheafCechEquiv R N F G f m 0 ((k + 1) - 0) (by omega)
        ((serreCechComponentSheafDifferential R N (commonTwistTotalSheafComplex R N F G f)
          k ⟨0, hp⟩).hom (commonTwistTotalToComponent R N F G f hN k ⟨0, hp⟩ x)) =
      moduleCechLinearMap (commonTwistDifferential R N F G f m) 0
        (commonTwistTotalSheafCechEquiv R N F G f (m + 1) 0 (k - 0) (by omega)
          (commonTwistTotalToComponent R N F G f hN k ⟨0, hp⟩ x)) :=
    commonTwistTotalSheafCechEquiv_component_sheaf R N F G f m k ⟨0, hp⟩ hk _
  have hproj' :
      commonTwistTotalSheafCechEquiv R N F G f (m + 1) 0 (k - 0) (by omega)
        (commonTwistTotalToComponent R N F G f hN k ⟨0, hp⟩ x) =
      (commonTwistTotalPrimalSign (-((m + 1 : ℕ) : ℤ)) 0 : ℤ) •
        commonTwistColumnActual R N F G f hN (m + 1) 0 k (by omega) x :=
    commonTwistTotalSheafCechEquiv_toComponent R N F G f hN (m + 1) k ⟨0, hp⟩
      (by change k + ((m + 1 : ℕ) : ℤ) = (0 : ℤ); omega) x
  rw [hproj, commonTwistTotalCechContribution_zero, zero_add, map_zsmul,
    hrow, hproj', map_zsmul, commonTwistTotalColumnActual_d_zero R N F G f hN m k hk]
  simp only [Fin.val_zero, Fin.val_mk, Nat.cast_zero, commonTwistTotalPrimalSign, mul_zero,
    Int.negOnePow_zero, Units.val_one, one_smul]

/-- In positive Cech degree both original blocks have exactly the required sign. -/
theorem commonTwistTotalComponentEquation_succ (m q : ℕ) (k : ℤ)
    (hk : k + m = q) (hp : q + 1 < N + 1)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistTotalComponentEquation R N F G f hN k ⟨q + 1, hp⟩ x := by
  unfold commonTwistTotalComponentEquation
  apply (commonTwistTotalSheafCechEquiv R N F G f m (q + 1)
    ((k + 1) - ((q + 1 : ℕ) : ℤ)) (by omega)).injective
  have htarget : k + 1 + m = ((q + 1 : ℕ) : ℤ) := by omega
  have hsource : k + (m + 1 : ℕ) = ((q + 1 : ℕ) : ℤ) := by omega
  rw [commonTwistTotalSheafCechEquiv_toComponent R N F G f hN m (k + 1)
      ⟨q + 1, hp⟩ htarget,
    map_add, map_zsmul,
    commonTwistTotalSheafCechEquiv_component_sheaf R N F G f m k ⟨q + 1, hp⟩ htarget,
    commonTwistTotalSheafCechEquiv_toComponent R N F G f hN (m + 1) k
      ⟨q + 1, hp⟩ hsource x,
    map_zsmul, commonTwistTotalColumnActual_d_succ R N F G f hN m q k hk,
    commonTwistTotalCechContribution_succ R N F G f hN m q k hk hp x,
    smul_add, smul_smul, smul_smul,
    commonTwistTotalPrimalSign_vertical_cast m q,
    commonTwistTotalPrimalSign_horizontal_cast m ((q + 1 : ℕ) : ℤ)]

/-- The component comparison intertwines both original differential terms. -/
theorem commonTwistTotalToComponent_comm (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistTotalToComponent R N F G f hN (k + 1) p
      (((commonTwistTotalCech R N F G f hN).d k (k + 1)).hom x) =
      commonTwistTotalCechContribution R N F G f hN k p x +
        (((p : ℤ).negOnePow : ℤ)) •
          (serreCechComponentSheafDifferential R N (commonTwistTotalSheafComplex R N F G f)
            k p).hom (commonTwistTotalToComponent R N F G f hN k p x) := by
  change commonTwistTotalComponentEquation R N F G f hN k p x
  by_cases hm : (k + 1) - (p : ℤ) ≤ 0
  · obtain ⟨m, hmk⟩ : ∃ m : ℕ, k + 1 + m = (p : ℤ) :=
      ⟨((p : ℤ) - (k + 1)).toNat, by omega⟩
    rcases p with ⟨q, hq⟩
    change k + 1 + m = (q : ℤ) at hmk
    cases q with
    | zero => exact commonTwistTotalComponentEquation_zero R N F G f hN m k (by omega) hq x
    | succ q => exact commonTwistTotalComponentEquation_succ R N F G f hN m q k (by omega) hq x
  · unfold commonTwistTotalComponentEquation
    haveI := (ModuleCat.isZero_iff_subsingleton).mp
      (commonTwistTotalComponent_isZero R N F G f (k + 1) p (by omega))
    exact Subsingleton.elim _ _

/-- The degreewise coordinate comparison is a genuine chain comparison. -/
theorem commonTwistTotalEquiv_comm (k : ℤ)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistTotalEquiv R N F G f hN (k + 1)
      (((commonTwistTotalCech R N F G f hN).d k (k + 1)).hom x) =
      ((serreCechTotal R N (commonTwistTotalSheafComplex R N F G f)).d k (k + 1)).hom
        (commonTwistTotalEquiv R N F G f hN k x) := by
  apply (serreCechTotalComponentsEquiv R N (commonTwistTotalSheafComplex R N F G f) (k + 1)).injective
  funext p
  change (serreCechComponentProjection R N (commonTwistTotalSheafComplex R N F G f)
      (k + 1) p).hom _ =
    (serreCechComponentProjection R N (commonTwistTotalSheafComplex R N F G f)
      (k + 1) p).hom _
  rw [commonTwistTotalEquiv_projection]
  have hd := congrArg (fun g : (serreCechTotal R N (commonTwistTotalSheafComplex R N F G f)).X k ⟶
    serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) (k + 1) p =>
      g.hom (commonTwistTotalEquiv R N F G f hN k x))
    (serreCechTotal_d_projection R N (commonTwistTotalSheafComplex R N F G f) k p)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_sum,
    ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Units.smul_def] at hd
  rw [hd]
  refine (commonTwistTotalToComponent_comm R N F G f hN k p x).trans ?_
  apply congrArg₂ (· + ·)
  · unfold commonTwistTotalCechContribution
    apply Finset.sum_congr rfl
    intro q hq
    exact congrArg
      (serreCechComponentCechBlock R N (commonTwistTotalSheafComplex R N F G f) k q p).hom
      (commonTwistTotalEquiv_projection R N F G f hN k q x).symm
  · exact congrArg
      (fun z => (((p : ℤ).negOnePow : ℤ)) •
        (serreCechComponentSheafDifferential R N (commonTwistTotalSheafComplex R N F G f) k p).hom z)
      (commonTwistTotalEquiv_projection R N F G f hN k p x).symm

/-- The original all-column Laurent total and the actual sheaf-Cech total,
with the unique component sign dictated by their unchanged conventions. -/
def commonTwistTotalIso :
    commonTwistTotalCech R N F G f hN ≅
      serreCechTotal R N (commonTwistTotalSheafComplex R N F G f) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun k => (commonTwistTotalEquiv R N F G f hN k).toModuleIso) ?_
  intro k l hkl
  have hl : l = k + 1 := hkl.symm
  subst l
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (commonTwistTotalEquiv_comm R N F G f hN k x).symm

/-- Readback from the actual cochain isomorphism retains the explicit coordinates. -/
theorem commonTwistTotalIso_projection (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    (serreCechComponentProjection R N (commonTwistTotalSheafComplex R N F G f) k p).hom
      (((commonTwistTotalIso R N F G f hN).hom.f k).hom x) =
        commonTwistTotalToComponent R N F G f hN k p x :=
  commonTwistTotalEquiv_projection R N F G f hN k p x

end ArithCoh.SerreLambda
