module

public import RequestProject.SerreLambda.CommonTwistTotalCoordinates

/-! The two unchanged differential blocks in the actual primal coordinates.
The only boundary case is Cech degree zero; the incoming next resolution
column is retained there. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

def commonTwistTotalCechDifferential (m q : ℕ) :
    actualModuleCochains (commonTwistTerm R N F G f m) q →ₗ[R]
      actualModuleCochains (commonTwistTerm R N F G f m) (q + 1) :=
  concentratedDifferential
    (baseCechSystem (baseAction (pnBase R N) (commonTwistTerm R N F G f m))
      (pnSys R N)) (q + 1)

/-- In every column, the original vertical sign and unsigned horizontal
matrix become the genuine Cech and sheaf maps under actual coordinates. -/
theorem commonTwistTotalColumnActual_d_succ (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistColumnActual R N F G f hN m (q + 1) (k + 1) (by omega)
      (((commonTwistTotalCech R N F G f hN).d k (k + 1)).hom x) =
      (((-(m : ℤ)).negOnePow : ℤ)) • commonTwistTotalCechDifferential R N F G f m q
        (commonTwistColumnActual R N F G f hN m q k hk x) +
      moduleCechLinearMap (commonTwistDifferential R N F G f m) (q + 1)
        (commonTwistColumnActual R N F G f hN (m + 1) (q + 1) k (by omega) x) := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ)) (q + 1)).injective
  rw [commonTwistColumnActual_laurent, map_add, map_zsmul]
  funext l
  apply Subtype.ext
  simp only [Pi.add_apply, Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul_of_tower]
  have hv := twistSumCechLaurentEquiv_d (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ)) q
    (commonTwistColumnActual R N F G f hN m q k hk x) l
  have hh := twistSumCechLaurentEquiv_map (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f (m + 1)).rank =>
      -((commonTwistPresentation R N F G f (m + 1)).degree : ℤ))
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ))
    (commonTwistDifferential R N F G f m) (q + 1)
    (commonTwistColumnActual R N F G f hN (m + 1) (q + 1) k (by omega) x) l
  rw [commonTwistColumnActual_laurent] at hv hh
  exact (commonTwistTotal_d_column R N F G f hN m k x l).trans
    (congrArg₂ (· + ·) (congrArg (fun z => (((-(m : ℤ)).negOnePow : ℤ)) • z) hv.symm) hh.symm)

/-- Cech degree zero still receives the original next-resolution-column
boundary. Only the nonexistent negative Cech component vanishes. -/
theorem commonTwistTotalColumnActual_d_zero (m : ℕ) (k : ℤ) (hk : k + 1 + m = 0)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistColumnActual R N F G f hN m 0 (k + 1) hk
      (((commonTwistTotalCech R N F G f hN).d k (k + 1)).hom x) =
      moduleCechLinearMap (commonTwistDifferential R N F G f m) 0
        (commonTwistColumnActual R N F G f hN (m + 1) 0 k (by omega) x) := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ)) 0).injective
  rw [commonTwistColumnActual_laurent]
  funext l
  apply Subtype.ext
  have hh := twistSumCechLaurentEquiv_map (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f (m + 1)).rank =>
      -((commonTwistPresentation R N F G f (m + 1)).degree : ℤ))
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ))
    (commonTwistDifferential R N F G f m) 0
    (commonTwistColumnActual R N F G f hN (m + 1) 0 k (by omega) x) l
  rw [commonTwistColumnActual_laurent] at hh
  apply Eq.trans ?_ hh.symm
  have hd := commonTwistTotal_d_column R N F G f hN m k x l
  have hl : l.1 < (commonTwistPolyData R N F G f hN).rank (-(m : ℤ)) := by
    change l.1 < commonTwistRank R N F G f (-(m : ℤ))
    rw [commonTwistRank_nat R N F G f m rfl]
    exact l.2
  have hz := eq_zero_of_mem_laurentTerm_neg ((x.2 (-(m : ℤ)) l).1 hl) (by omega)
  rw [hz, map_zero, smul_zero, zero_add] at hd
  exact hd

/-- Extension coordinates for a prescribed original negative sheaf column. -/
def commonTwistTotalSheafCechEquiv (m q : ℕ) (j : ℤ) (hj : -(m : ℤ) = j) :
    actualModuleCochains ((commonTwistTotalSheafComplex R N F G f).X j) q ≃ₗ[R]
      actualModuleCochains (commonTwistTerm R N F G f m) q :=
  (HomologicalComplex.Hom.isoApp ((serreSheafCechFunctor R N).mapIso
    ((commonTwistTotalSheafChain R N F G f).extendXIso ComplexShape.embeddingDownNat hj)) q).toLinearEquiv

/-- The prescribed sheaf differential is unchanged by the extension coordinates. -/
theorem commonTwistTotalSheafCechEquiv_sheaf (m q : ℕ) (j j' : ℤ)
    (hj : -((m + 1 : ℕ) : ℤ) = j) (hj' : -(m : ℤ) = j')
    (x : actualModuleCochains ((commonTwistTotalSheafComplex R N F G f).X j) q) :
    commonTwistTotalSheafCechEquiv R N F G f m q j' hj'
      (moduleCechLinearMap ((commonTwistTotalSheafComplex R N F G f).d j j') q x) =
      moduleCechLinearMap (commonTwistDifferential R N F G f m) q
        (commonTwistTotalSheafCechEquiv R N F G f (m + 1) q j hj x) := by
  have hd : (commonTwistTotalSheafComplex R N F G f).d j j' ≫
      ((commonTwistTotalSheafChain R N F G f).extendXIso ComplexShape.embeddingDownNat hj').hom =
    ((commonTwistTotalSheafChain R N F G f).extendXIso ComplexShape.embeddingDownNat hj).hom ≫
      commonTwistDifferential R N F G f m := by
    rw [HomologicalComplex.extend_d_eq _ _ hj hj', commonTwistTotalSheafChain_d]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change moduleCechLinearMap
      ((commonTwistTotalSheafChain R N F G f).extendXIso ComplexShape.embeddingDownNat hj').hom q
      (moduleCechLinearMap ((commonTwistTotalSheafComplex R N F G f).d j j') q x) =
    moduleCechLinearMap (commonTwistDifferential R N F G f m) q
      (moduleCechLinearMap
        ((commonTwistTotalSheafChain R N F G f).extendXIso ComplexShape.embeddingDownNat hj).hom q x)
  have h := congrArg (fun g => moduleCechLinearMap g q) hd
  dsimp only at h
  rw [← moduleCechLinearMap_comp, ← moduleCechLinearMap_comp] at h
  exact congrArg (fun g => g x) h

/-- Equal descriptions of one original sheaf column give the same transport. -/
theorem commonTwistTotalSheafCechEquiv_transport (m q : ℕ) (j j' : ℤ)
    (hj : -(m : ℤ) = j) (hj' : -(m : ℤ) = j')
    (x : actualModuleCochains ((commonTwistTotalSheafComplex R N F G f).X j) q) :
    commonTwistTotalSheafCechEquiv R N F G f m q j' hj'
      ((eqToHom (congrArg (fun a : ℤ =>
        ((serreSheafCechFunctor R N).obj ((commonTwistTotalSheafComplex R N F G f).X a)).X q)
        (hj.symm.trans hj'))).hom x) =
    commonTwistTotalSheafCechEquiv R N F G f m q j hj x := by
  subst j
  subst j'
  rfl

/-- The actual component projection has exactly the fixed primal sign. -/
theorem commonTwistTotalSheafCechEquiv_toComponent (m : ℕ) (k : ℤ) (p : Fin (N + 1))
    (hk : k + m = (p : ℤ)) (x : (commonTwistTotalCech R N F G f hN).X k) :
    commonTwistTotalSheafCechEquiv R N F G f m p.val (k - (p : ℤ)) (by omega)
      (commonTwistTotalToComponent R N F G f hN k p x) =
      (commonTwistTotalPrimalSign (-(m : ℤ)) p : ℤ) •
        commonTwistColumnActual R N F G f hN m p.val k hk x := by
  classical
  have hp : k - (p : ℤ) ≤ 0 := by omega
  have hm : ((p : ℤ) - k).toNat = m := by omega
  subst m
  simp only [commonTwistTotalToComponent, dif_pos hp, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap]
  have he : k - (p : ℤ) = -(((p : ℤ) - k).toNat : ℤ) := by omega
  simpa only [he] using (commonTwistTotalComponentEquiv R N F G f k p hp).apply_symm_apply
    ((commonTwistTotalPrimalSign (k - (p : ℤ)) p : ℤ) •
      commonTwistColumnActual R N F G f hN ((p : ℤ) - k).toNat p.val k (by omega) x)

/-- The original sheaf block in retained actual component coordinates. -/
theorem commonTwistTotalSheafCechEquiv_component_sheaf (m : ℕ) (k : ℤ) (p : Fin (N + 1))
    (hk : k + 1 + m = (p : ℤ))
    (x : serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p) :
    commonTwistTotalSheafCechEquiv R N F G f m p.val ((k + 1) - (p : ℤ)) (by omega)
      ((serreCechComponentSheafDifferential R N (commonTwistTotalSheafComplex R N F G f) k p).hom x) =
      moduleCechLinearMap (commonTwistDifferential R N F G f m) p.val
        (commonTwistTotalSheafCechEquiv R N F G f (m + 1) p.val
          (k - (p : ℤ)) (by omega) x) :=
  commonTwistTotalSheafCechEquiv_sheaf R N F G f m p.val _ _ (by omega) (by omega) x

/-- The original Cech block in retained actual component coordinates. -/
theorem commonTwistTotalSheafCechEquiv_component_cech (m : ℕ) (k : ℤ)
    (p q : Fin (N + 1)) (hk : k + m = (p : ℤ)) (hpq : p.val + 1 = q.val)
    (x : serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p) :
    commonTwistTotalSheafCechEquiv R N F G f m q.val ((k + 1) - (q : ℤ)) (by omega)
      ((serreCechComponentCechBlock R N (commonTwistTotalSheafComplex R N F G f) k p q).hom x) =
      (((serreSheafCechFunctor R N).obj (commonTwistTerm R N F G f m)).d p.val q.val).hom
        (commonTwistTotalSheafCechEquiv R N F G f m p.val (k - (p : ℤ)) (by omega) x) := by
  rw [serreCechComponentCechBlock_next R N _ k p q (by omega)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  have ht := commonTwistTotalSheafCechEquiv_transport R N F G f m q.val
    (k - (p : ℤ)) ((k + 1) - (q : ℤ)) (by omega) (by omega)
    ((((serreSheafCechFunctor R N).obj ((commonTwistTotalSheafComplex R N F G f).X
      (k - (p : ℤ)))).d p.val q.val).hom x)
  apply ht.trans
  have h := (((serreSheafCechFunctor R N).map
    ((commonTwistTotalSheafChain R N F G f).extendXIso ComplexShape.embeddingDownNat
      (show -(m : ℤ) = k - (p : ℤ) from by omega)).hom).comm p.val q.val)
  exact congrArg (fun g => g.hom x) h.symm

/-- The adjacent sheaf-Cech arrow is the original concentrated differential. -/
theorem commonTwistTotalSheafCech_d (m q : ℕ) :
    (((serreSheafCechFunctor R N).obj (commonTwistTerm R N F G f m)).d q (q + 1)).hom =
      commonTwistTotalCechDifferential R N F G f m q := by
  change ((systemCechComplex
    (baseCechSystem (baseAction (pnBase R N) (commonTwistTerm R N F G f m))
      (pnSys R N))).d q (q + 1)).hom = _
  unfold systemCechComplex
  rw [CochainComplex.of_d]
  rfl

end ArithCoh.SerreLambda
