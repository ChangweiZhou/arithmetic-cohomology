module

public import RequestProject.Mumford.CurveTensorCochain
public import RequestProject.Mumford.NatBicomplexCoordinates
public import RequestProject.SerreLambda.FullCechTruncation

/-!
# The genuine tensor total is the actual three-term signed tensor square

The native antidiagonal coproduct inclusions identify degrees zero, one and
two with the original tensor modules. All other tensor components are
genuinely zero because an original two-term factor is zero. The degree-one
coordinates are ordered `(V ⊗ W, W ⊗ V)`.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped TensorProduct ZeroObject

namespace ArithCoh.Mumford.CurveTensorTotalIso

open ArithCoh.SerreLambda CurveTensorComplex NatBicomplexCoordinates

variable {R V W : Type} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (d : V →ₗ[R] W)

abbrev curveComplex := twoTermCochain d
abbrev tensorTotal := HomologicalComplex.tensorObj (curveComplex d) (curveComplex d)

abbrev tensorBicomplex :=
  (((curriedTensor (ModuleCat R)).mapBifunctorHomologicalComplex (.up ℕ) (.up ℕ)).obj
    (curveComplex d)).obj (curveComplex d)

abbrev summand (p q n : ℕ) (h : p + q = n) :=
  HomologicalComplex.ιTensorObj (curveComplex d) (curveComplex d) p q n h

/-- An original two-term factor has a genuinely zero higher term. -/
theorem factor_isZero (p : ℕ) (hp : 2 ≤ p) : IsZero ((curveComplex d).X p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 2 q]
  change IsZero (0 : ModuleCat R)
  exact isZero_zero _

/-- Every extraneous antidiagonal summand is an actual zero tensor module. -/
theorem component_isZero (p q : ℕ) (h : 2 ≤ p ∨ 2 ≤ q) :
    IsZero ((curveComplex d).X p ⊗ (curveComplex d).X q) := by
  rcases h with hp | hq
  · exact (tensorRight ((curveComplex d).X q)).map_isZero (factor_isZero d p hp)
  · exact (tensorLeft ((curveComplex d).X p)).map_isZero (factor_isZero d q hq)

/-- The native finite antidiagonal coproduct is genuinely zero in higher degrees. -/
theorem tensorTotal_isZero (n : ℕ) (hn : 3 ≤ n) : IsZero ((tensorTotal d).X n) := by
  have hz : IsZero (⨁ component (tensorBicomplex d) n) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply biproduct.hom_ext'
    intro pq
    exact (component_isZero d pq.val.1 pq.val.2 (by omega)).eq_of_src _ _
  exact (totalBiproductIso (tensorBicomplex d) n).isZero_iff.mp hz

/-- The literal projection of each genuine tensor summand to its three-term carrier. -/
def projectSummand (n p q : ℕ) (h : p + q = n) :
    (curveComplex d).X p ⊗ (curveComplex d).X q ⟶ (tensorSquareCochain d).X n := by
  rcases p with _ | _ | p
  · rcases q with _ | _ | q
    · obtain rfl : n = 0 := by omega
      exact 𝟙 _
    · obtain rfl : n = 1 := by omega
      exact ModuleCat.ofHom (LinearMap.inl R (V ⊗[R] W) (W ⊗[R] V))
    · exact 0
  · rcases q with _ | _ | q
    · obtain rfl : n = 1 := by omega
      exact ModuleCat.ofHom (LinearMap.inr R (V ⊗[R] W) (W ⊗[R] V))
    · obtain rfl : n = 2 := by omega
      exact 𝟙 _
    · exact 0
  · exact 0

/-- The forward map comes from the native coproduct universal property. -/
def totalCoordinate (n : ℕ) : (tensorTotal d).X n ⟶ (tensorSquareCochain d).X n :=
  HomologicalComplex.mapBifunctorDesc (projectSummand d n)

@[reassoc] theorem summand_totalCoordinate (p q n : ℕ) (h : p + q = n) :
    summand d p q n h ≫ totalCoordinate d n = projectSummand d n p q h := by
  exact HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := curveComplex d) (K₂ := curveComplex d)
    (F := curriedTensor (ModuleCat R)) (c := .up ℕ) (projectSummand d n) p q h

/-- The inverse retains the literal native tensor summand inclusions. -/
def totalInverse : ∀ n, (tensorSquareCochain d).X n ⟶ (tensorTotal d).X n
  | 0 => summand d 0 0 0 rfl
  | 1 => ModuleCat.ofHom (LinearMap.fst R (V ⊗[R] W) (W ⊗[R] V)) ≫ summand d 0 1 1 rfl +
      ModuleCat.ofHom (LinearMap.snd R (V ⊗[R] W) (W ⊗[R] V)) ≫ summand d 1 0 1 rfl
  | 2 => summand d 1 1 2 rfl
  | _ + 3 => 0

theorem totalInverse_totalCoordinate (n : ℕ) :
    totalInverse d n ≫ totalCoordinate d n = 𝟙 _ := by
  rcases n with _ | _ | _ | n
  · rw [totalInverse, summand_totalCoordinate]
    rfl
  · rw [totalInverse, Preadditive.add_comp, Category.assoc, Category.assoc,
      summand_totalCoordinate, summand_totalCoordinate]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (x, 0) + (0, y) = (x, y)
    simp
  · rw [totalInverse, summand_totalCoordinate]
    rfl
  · exact (isZero_zero (ModuleCat R)).eq_of_src _ _

theorem totalCoordinate_totalInverse (n : ℕ) :
    totalCoordinate d n ≫ totalInverse d n = 𝟙 _ := by
  rcases n with _ | _ | _ | n
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    have hp : p = 0 := by change p + q = 0 at h; omega
    have hq : q = 0 := by change p + q = 0 at h; omega
    subst p; subst q
    rw [summand_totalCoordinate_assoc]
    simp [projectSummand, totalInverse]
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change p + q = 1 at h
    have hpq : p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 := by omega
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [summand_totalCoordinate_assoc]
      simp only [projectSummand, totalInverse, Preadditive.comp_add,
        Category.comp_id]
      apply ModuleCat.hom_ext
      ext z
      change (summand d 0 1 1 rfl).hom z + (summand d 1 0 1 rfl).hom 0 =
        (summand d 0 1 1 rfl).hom z
      simp
    ·
      rw [summand_totalCoordinate_assoc]
      simp only [projectSummand, totalInverse, Preadditive.comp_add,
        Category.comp_id]
      apply ModuleCat.hom_ext
      ext z
      change (summand d 0 1 1 rfl).hom 0 + (summand d 1 0 1 rfl).hom z =
        (summand d 1 0 1 rfl).hom z
      simp
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change p + q = 2 at h
    by_cases hpq : p = 1 ∧ q = 1
    · rcases hpq with ⟨rfl, rfl⟩
      rw [summand_totalCoordinate_assoc]
      simp [projectSummand, totalInverse]
    · exact (component_isZero d p q (by omega)).eq_of_src _ _
  · exact (tensorTotal_isZero d (n + 3) (by omega)).eq_of_src _ _

/-- Actual object isomorphisms of the native tensor total and original signed square. -/
def totalComponentIso (n : ℕ) : (tensorTotal d).X n ≅ (tensorSquareCochain d).X n where
  hom := totalCoordinate d n
  inv := totalInverse d n
  hom_inv_id := totalCoordinate_totalInverse d n
  inv_hom_id := totalInverse_totalCoordinate d n

/-- Both native tensor differential directions, followed by the literal coordinates. -/
theorem summand_differential_coordinate (p q n : ℕ) (h : p + q = n) :
    summand d p q n h ≫ (tensorTotal d).d n (n + 1) ≫ totalCoordinate d (n + 1) =
      ((curveComplex d).d p (p + 1) ▷ (curveComplex d).X q) ≫
        projectSummand d (n + 1) (p + 1) q (by omega) +
      ((-1 : ℤˣ) ^ p) •
        (((curveComplex d).X p ◁ (curveComplex d).d q (q + 1)) ≫
          projectSummand d (n + 1) p (q + 1) (by omega)) := by
  rw [← Category.assoc, CechTensorTotal.summand_differential,
    Preadditive.add_comp]
  simp only [Category.assoc, summand_totalCoordinate, Units.smul_def,
    Preadditive.zsmul_comp]

/-- The native degree-zero tensor differential is the original two-term Leibniz map. -/
theorem totalCoordinate_comm_zero :
    totalCoordinate d 0 ≫ (tensorSquareCochain d).d 0 1 =
      (tensorTotal d).d 0 1 ≫ totalCoordinate d 1 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have hp : p = 0 := by change p + q = 0 at h; omega
  have hq : q = 0 := by change p + q = 0 at h; omega
  subst p; subst q
  rw [summand_totalCoordinate_assoc, summand_differential_coordinate]
  simp only [projectSummand, pow_zero, one_smul, tensorSquareCochain_d_zero]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change (x ⊗ₜ[R] d y, d x ⊗ₜ[R] y) =
    (0, d x ⊗ₜ[R] y) + (x ⊗ₜ[R] d y, 0)
  simp

/-- The native degree-one differential retains the negative second Leibniz term. -/
theorem totalCoordinate_comm_one :
    totalCoordinate d 1 ≫ (tensorSquareCochain d).d 1 2 =
      (tensorTotal d).d 1 2 ≫ totalCoordinate d 2 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = 1 at h
  have hpq : p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 := by omega
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [summand_totalCoordinate_assoc, summand_differential_coordinate]
    simp only [curveComplex, projectSummand, pow_zero, one_smul,
      tensorSquareCochain_d_one, twoTermCochain_d_succ,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, add_zero]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change V at x
    change W at y
    change d x ⊗ₜ[R] y + -(d.lTensor W) 0 = d x ⊗ₜ[R] y
    simp
  · rw [summand_totalCoordinate_assoc, summand_differential_coordinate]
    simp only [curveComplex, projectSummand, pow_one,
      tensorSquareCochain_d_one, twoTermCochain_d_succ,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_add,
      Units.smul_def, Units.coe_neg_one, neg_one_smul]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change W at x
    change V at y
    change (d.rTensor W) 0 + -(x ⊗ₜ[R] d y) = -(x ⊗ₜ[R] d y)
    simp

theorem totalCoordinate_comm (n : ℕ) :
    totalCoordinate d n ≫ (tensorSquareCochain d).d n (n + 1) =
      (tensorTotal d).d n (n + 1) ≫ totalCoordinate d (n + 1) := by
  rcases n with _ | _ | n
  · exact totalCoordinate_comm_zero d
  · exact totalCoordinate_comm_one d
  · exact (isZero_zero (ModuleCat R)).eq_of_tgt _ _

/-- A genuine cochain isomorphism from the native tensor total to the signed square. -/
def tensorTotalIso : tensorTotal d ≅ tensorSquareCochain d :=
  HomologicalComplex.Hom.isoOfComponents (totalComponentIso d) (by
    intro i j hij
    obtain rfl : j = i + 1 := hij.symm
    exact totalCoordinate_comm d i)

end ArithCoh.Mumford.CurveTensorTotalIso
