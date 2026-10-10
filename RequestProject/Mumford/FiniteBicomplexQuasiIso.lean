module

public import RequestProject.Mumford.FiniteBicomplexAcyclic

/-! Actual row quasi-isomorphisms give quasi-isomorphisms of the genuine finite
bicomplex total. The proof uses the actual total-map cone and its genuine
finite coordinates, retaining both signs and the original off-diagonal map. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.Mumford.FiniteBicomplexQuasiIso
open ArithCoh.SerreLambda SerreCechTotalCoordinates FiniteBicomplexAcyclic
variable {R : Type} [CommRing R]
variable {K L : HomologicalComplex₂ (ModuleCat R) (.up ℤ) (.up ℤ)}
  (φ : K ⟶ L) {N : ℕ}

abbrev totalMap := HomologicalComplex₂.total.map φ (.up ℤ)

def diagonalMap (p : ℤ) : diagonalRow K p ⟶ diagonalRow L p :=
  (CochainComplex.shiftFunctor (ModuleCat R) (-p)).map (φ.f p)

def diagonalCone (p : ℤ) : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.mappingCone (diagonalMap φ p)

theorem diagonalRow_d_apply
    (B : HomologicalComplex₂ (ModuleCat R) (.up ℤ) (.up ℤ))
    (p k : ℤ) (x : (diagonalRow B p).X k) :
    (diagonalRow B p).d k (k + 1) x = p.negOnePow • innerStep B k p x := by
  have h := congrArg (fun g => g.hom x) (diagonalRow_d B k p)
  simpa only [ModuleCat.hom_smul, LinearMap.smul_apply] using h

theorem totalCoordinates_eq_zero
    (B : HomologicalComplex₂ (ModuleCat R) (.up ℤ) (.up ℤ)) (N : ℕ)
    (hzero : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((B.X p).X m))
    (k : ℤ) (x : (B.total (.up ℤ)).X k)
    (hx : ∀ p : Fin (N + 1), (projection B k (p : ℤ)).hom x = 0) : x = 0 := by
  have h := congrArg (fun g => g.hom x) (finite_reconstruction B N hzero k)
  simpa only [ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.sum_apply,
    LinearMap.comp_apply, hx, map_zero, Finset.sum_const_zero,
    ModuleCat.hom_id, LinearMap.id_apply] using h.symm

/-- Extract one Cech coordinate of the actual mapping cone of Tot(f). -/
def ConeProjection (p : Fin (N + 1)) (k : ℤ) :
    (CochainComplex.mappingCone (totalMap φ)).X k →ₗ[R]
      (diagonalCone φ p).X k :=
  (serreConeCoordinates (diagonalMap φ p) k).symm.toLinearMap.comp
    ((LinearMap.prodMap (projection K (k + 1) p).hom
      (projection L k p).hom).comp
        (serreConeCoordinates (totalMap φ) k).toLinearMap)

/-- Insert a genuine diagonal cone element into the original total cone. -/
def ConeInclusion (p : Fin (N + 1)) (k : ℤ) :
    (diagonalCone φ p).X k →ₗ[R]
      (CochainComplex.mappingCone (totalMap φ)).X k :=
  (serreConeCoordinates (totalMap φ) k).symm.toLinearMap.comp
    ((LinearMap.prodMap (inclusion K (k + 1) p).hom
      (inclusion L k p).hom).comp
        (serreConeCoordinates (diagonalMap φ p) k).toLinearMap)

theorem ConeProjection_coordinates
        (p : Fin (N + 1)) (k : ℤ)
    (x : (CochainComplex.mappingCone (totalMap φ)).X k) :
    serreConeCoordinates (diagonalMap φ p) k
      (ConeProjection φ p k x) =
      ((projection K (k + 1) p).hom
        (serreConeCoordinates (totalMap φ) k x).1,
       (projection L k p).hom
        (serreConeCoordinates (totalMap φ) k x).2) :=
  (serreConeCoordinates (diagonalMap φ p) k).apply_symm_apply _

theorem ConeInclusion_coordinates
        (p : Fin (N + 1)) (k : ℤ) (x : (diagonalCone φ p).X k) :
    serreConeCoordinates (totalMap φ) k
      (ConeInclusion φ p k x) =
      ((inclusion K (k + 1) p).hom
        (serreConeCoordinates (diagonalMap φ p) k x).1,
       (inclusion L k p).hom
        (serreConeCoordinates (diagonalMap φ p) k x).2) :=
  (serreConeCoordinates (totalMap φ) k).apply_symm_apply _

theorem ConeProjection_inclusion_self
        (p : Fin (N + 1)) (k : ℤ) (x : (diagonalCone φ p).X k) :
    ConeProjection φ p k (ConeInclusion φ p k x) = x := by
  apply (serreConeCoordinates (diagonalMap φ p) k).injective
  rw [ConeProjection_coordinates, ConeInclusion_coordinates]
  apply Prod.ext
  · exact congrArg (fun g => g.hom
      (serreConeCoordinates (diagonalMap φ p) k x).1)
      (inclusion_projection_self K (k + 1) p)
  · exact congrArg (fun g => g.hom
      (serreConeCoordinates (diagonalMap φ p) k x).2)
      (inclusion_projection_self L k p)

theorem ConeProjection_inclusion_ne
        (p q : Fin (N + 1)) (hpq : p ≠ q) (k : ℤ)
    (x : (diagonalCone φ q).X k) :
    ConeProjection φ p k (ConeInclusion φ q k x) = 0 := by
  apply (serreConeCoordinates (diagonalMap φ p) k).injective
  rw [ConeProjection_coordinates, ConeInclusion_coordinates, map_zero]
  apply Prod.ext
  · exact congrArg (fun g => g.hom
      (serreConeCoordinates (diagonalMap φ q) k x).1)
      (inclusion_projection_ne K (k + 1) q p (by intro h; apply hpq; apply Fin.ext; omega))
  · exact congrArg (fun g => g.hom
      (serreConeCoordinates (diagonalMap φ q) k x).2)
      (inclusion_projection_ne L k q p (by intro h; apply hpq; apply Fin.ext; omega))

theorem ConeProjection_eq_zero
    (hzeroK : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((K.X p).X m))
    (hzeroL : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((L.X p).X m))
        (k : ℤ) (x : (CochainComplex.mappingCone (totalMap φ)).X k)
    (hx : ∀ p : Fin (N + 1), ConeProjection φ p k x = 0) : x = 0 := by
  apply (serreConeCoordinates (totalMap φ) k).injective
  rw [map_zero]
  have hcoord (p : Fin (N + 1)) := congrArg
    (serreConeCoordinates (diagonalMap φ p) k) (hx p)
  simp only [ConeProjection_coordinates, map_zero] at hcoord
  apply Prod.ext
  · exact totalCoordinates_eq_zero K N hzeroK (k + 1) _
      (fun p => congrArg Prod.fst (hcoord p))
  · exact totalCoordinates_eq_zero L N hzeroL k _
      (fun p => congrArg Prod.snd (hcoord p))

/-- Killing lower original Cech coordinates leaves exactly the actual diagonal
cone differential, including its unchanged off-diagonal coefficient map. -/
theorem ConeProjection_d_of_lower_zero
    (hzeroK : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((K.X p).X m))
    (hzeroL : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((L.X p).X m))
        (p : Fin (N + 1)) (k : ℤ)
    (x : (CochainComplex.mappingCone (totalMap φ)).X k)
    (hx : ∀ j : Fin (N + 1), j.val < p.val →
      ConeProjection φ j k x = 0) :
    ConeProjection φ p (k + 1)
      (((CochainComplex.mappingCone (totalMap φ)).d k (k + 1)).hom x) =
      ((diagonalCone φ p).d k (k + 1)).hom
        (ConeProjection φ p k x) := by
  have hcoordinates (j : Fin (N + 1)) (hj : j.val < p.val) :=
    congrArg (serreConeCoordinates (diagonalMap φ j) k) (hx j hj)
  simp only [ConeProjection_coordinates, map_zero] at hcoordinates
  have hleft : ∀ j : Fin (N + 1), j.val < p.val →
      (projection K (k + 1) j).hom
        (serreConeCoordinates (totalMap φ) k x).1 = 0 :=
    fun j hj => congrArg Prod.fst (hcoordinates j hj)
  have hright : ∀ j : Fin (N + 1), j.val < p.val →
      (projection L k j).hom
        (serreConeCoordinates (totalMap φ) k x).2 = 0 :=
    fun j hj => congrArg Prod.snd (hcoordinates j hj)
  have hcoord := ConeProjection_coordinates φ p k x
  have hcoord₀ := congrArg Prod.fst hcoord
  have hcoord₁ := congrArg Prod.snd hcoord
  apply (serreConeCoordinates (diagonalMap φ p) (k + 1)).injective
  rw [ConeProjection_coordinates]
  dsimp only [diagonalCone]
  apply Prod.ext
  · change (projection K ((k + 1) + 1) p).hom
        (serreConeCoordinates (totalMap φ) (k + 1)
          (((CochainComplex.mappingCone (totalMap φ)).d k (k + 1)).hom x)).1 = _
    rw [serreConeCoordinates_d_fst, map_neg, serreConeCoordinates_d_fst]
    have hdiag := (congrArg
      ((diagonalRow K p).d (k + 1) (k + 1 + 1)).hom hcoord₀).trans
      (diagonalRow_d_apply K p (k + 1) _)
    exact congrArg Neg.neg
      ((differential_projection_of_lower_zero K N hzeroK (k + 1) p
        (serreConeCoordinates (totalMap φ) k x).1 hleft).trans hdiag.symm)
  · change (projection L (k + 1) p).hom
        (serreConeCoordinates (totalMap φ) (k + 1)
          (((CochainComplex.mappingCone (totalMap φ)).d k (k + 1)).hom x)).2 = _
    rw [serreConeCoordinates_d_snd, map_add, serreConeCoordinates_d_snd]
    have hmap := congrArg (fun g => g.hom
      (serreConeCoordinates (totalMap φ) k x).1)
      (totalMap_projection φ (k + 1) p)
    have hmap' : (projection L (k + 1) p).hom
        (((totalMap φ).f (k + 1)).hom
          (serreConeCoordinates (totalMap φ) k x).1) =
      ((diagonalMap φ p).f (k + 1)).hom
        ((projection K (k + 1) p).hom
          (serreConeCoordinates (totalMap φ) k x).1) := hmap
    have hdiag := (congrArg ((diagonalRow L p).d k (k + 1)).hom
      hcoord₁).trans (diagonalRow_d_apply L p k _)
    exact congrArg₂ (· + ·)
      (hmap'.trans (congrArg ((diagonalMap φ p).f (k + 1)).hom hcoord₀).symm)
      ((differential_projection_of_lower_zero L N hzeroL k p
        (serreConeCoordinates (totalMap φ) k x).2 hright).trans hdiag.symm)

/-- Quasi-isomorphisms of the actual Cech rows give a quasi-isomorphism of the
genuine total map, through its actual finite-filtered mapping cone. -/
theorem totalMap_quasiIso_of_rows
    (hzeroK : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((K.X p).X m))
    (hzeroL : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((L.X p).X m))
        (hrows : ∀ p : Fin (N + 1), QuasiIso (φ.f (p : ℤ))) :
    QuasiIso (totalMap φ) := by
  apply (serreMappingCone_acyclic_iff_quasiIso _).1
  apply serreFiniteCech_acyclic
    (CochainComplex.mappingCone (totalMap φ)) N
    (fun p : Fin (N + 1) => diagonalCone φ (p : ℤ))
    (ConeProjection φ) (ConeInclusion φ)
  · exact ConeProjection_inclusion_self φ
  · exact ConeProjection_inclusion_ne φ
  · exact ConeProjection_eq_zero φ hzeroK hzeroL
  · intro p k l x hx
    by_cases hkl : k + 1 = l
    · subst l
      exact ConeProjection_d_of_lower_zero φ hzeroK hzeroL p k x hx
    · rw [(CochainComplex.mappingCone (totalMap φ)).shape k l hkl,
        (diagonalCone φ p).shape k l hkl]
      simp
  · intro p
    apply (serreMappingCone_acyclic_iff_quasiIso _).2
    exact (CochainComplex.quasiIso_shift_iff (φ.f (p : ℤ))
      (-(p : ℤ))).2 (hrows p)


end ArithCoh.Mumford.FiniteBicomplexQuasiIso
