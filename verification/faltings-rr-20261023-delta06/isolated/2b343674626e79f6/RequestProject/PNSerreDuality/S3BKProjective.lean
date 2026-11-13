module

public import RequestProject.PNSerreDuality.S3BLocalTrace
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Projectivity of the actual S3B Laurent total

Each Laurent term splits off the finite product of ambient Laurent modules by
coefficient admissibility and Čech cardinality. In each total degree only the
finite column interval `[k-N,k]` and finitely many twist slots occur. The actual
S3B total therefore has projective terms and vanishes above degree `N`, so it is
K-projective. No projectivity assertion is made about the resolved sheaf's Čech
complex.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Finset ArithCoh.CechSys ArithCoh.Laurent
open AlgebraicGeometry ArithCoh.Projective

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

private theorem finitePi_projective {ι : Type} [Fintype ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Projective R (M i)] : Module.Projective R (∀ i, M i) :=
  Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := M))

open scoped Classical in
private def laurentTermFilter (n k : ℤ) :
    (constSys (Fin (N + 1)) R).Cochain →ₗ[R] (constSys (Fin (N + 1)) R).Cochain where
  toFun c I := if 0 ≤ k ∧ (I.card : ℤ) = k + 1 then
    (c I).filter (fun a => ∑ i, a i = n ∧ neg a ⊆ I) else 0
  map_add' c d := by
    classical
    funext I
    split_ifs with h <;> simp [h, Finsupp.filter_add]
  map_smul' r c := by
    classical
    funext I
    split_ifs with h <;> simp_all [Finsupp.filter_smul]

private lemma laurentTermFilter_mem (n k : ℤ)
    (c : (constSys (Fin (N + 1)) R).Cochain) :
    laurentTermFilter n k c ∈ laurentTerm R N n k := by
  classical
  refine ⟨?_, ?_⟩
  · intro I a ha
    change a ∈ (if 0 ≤ k ∧ (I.card : ℤ) = k + 1 then
      (c I).filter (fun a => ∑ i, a i = n ∧ neg a ⊆ I) else 0).support at ha
    split_ifs at ha with h
    · exact (Finset.mem_filter.mp ha).2
    · simp at ha
  · intro I h
    simp [laurentTermFilter, h]

private lemma laurentTermFilter_eq_self {n k : ℤ}
    {c : (constSys (Fin (N + 1)) R).Cochain} (hc : c ∈ laurentTerm R N n k) :
    laurentTermFilter n k c = c := by
  classical
  funext I
  change (if 0 ≤ k ∧ (I.card : ℤ) = k + 1 then
    (c I).filter (fun a => ∑ i, a i = n ∧ neg a ⊆ I) else 0) = c I
  split_ifs with h
  · exact (Finsupp.filter_eq_self_iff _ _).mpr fun a ha =>
      hc.1 I a (Finsupp.mem_support_iff.mpr ha)
  · exact (hc.2 I h).symm

/-- Every actual admissible Laurent Čech term is a direct summand of a finite
product of free Laurent modules. -/
instance laurentTerm_projective (n k : ℤ) : Module.Projective R (laurentTerm R N n k) := by
  classical
  letI : Module.Projective R (constSys (Fin (N + 1)) R).Cochain :=
    finitePi_projective (fun _ : Finset (Fin (N + 1)) => L (Fin (N + 1)) R)
  apply Module.Projective.of_split (laurentTerm R N n k).subtype
    ((laurentTermFilter n k).codRestrict _ (laurentTermFilter_mem n k))
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact laurentTermFilter_eq_self x.property

/-- The finite product of the genuine Laurent terms that can occur in degree `k`. -/
private abbrev TotDegreeWindow (P : PolyData R N) (k : ℤ) :=
  ∀ j : ↥(Icc (k - N) k), Fin (P.rank j) → laurentTerm R N (P.deg j) (k - j)

private def totWindowRestrict (P : PolyData R N) (k : ℤ) :
    totTerm P (allSlots P) k →ₗ[R] TotDegreeWindow P k where
  toFun x j l := ⟨x.val j l, (x.property j l).1 l.isLt⟩
  map_add' x y := by rfl
  map_smul' r x := by rfl

open scoped Classical in
private def totWindowExtend (P : PolyData R N) (k : ℤ) :
    TotDegreeWindow P k →ₗ[R] totTerm P (allSlots P) k where
  toFun x := ⟨fun j l => if hj : j ∈ Icc (k - N) k then
    if hl : l < P.rank j then (x ⟨j, hj⟩ ⟨l, hl⟩).val else 0 else 0, by
      intro j l
      constructor
      · intro hl
        change l < P.rank j at hl
        by_cases hj : j ∈ Icc (k - N) k
        · simpa only [dif_pos hj, dif_pos hl] using (x ⟨j, hj⟩ ⟨l, hl⟩).property
        · simp only [dif_neg hj]
          exact zero_mem _
      · intro hl
        change ¬ l < P.rank j at hl
        by_cases hj : j ∈ Icc (k - N) k <;> simp [hj, hl]⟩
  map_add' x y := by
    classical
    apply Subtype.ext
    funext j l
    dsimp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp_all
  map_smul' r x := by
    classical
    apply Subtype.ext
    funext j l
    dsimp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp_all

private lemma totWindowExtend_restrict (P : PolyData R N) (k : ℤ) :
    (totWindowExtend P k).comp (totWindowRestrict P k) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext j l
  change (if hj : j ∈ Icc (k - N) k then
    if hl : l < P.rank j then x.val j l else 0 else 0) = x.val j l
  by_cases hj : j ∈ Icc (k - N) k
  · rw [dif_pos hj]
    by_cases hl : l < P.rank j
    · rw [dif_pos hl]
    · rw [dif_neg hl]
      exact ((x.property j l).2 hl).symm
  · rw [dif_neg hj]
    exact (totTerm_eq_zero_of_outside P x.property j l hj).symm

/-- Finite degree support, rather than finiteness of the whole resolution,
ensures projectivity of each Laurent total term. -/
instance totTerm_allSlots_projective (P : PolyData R N) (k : ℤ) :
    Module.Projective R (totTerm P (allSlots P) k) := by
  classical
  letI (j : ↥(Icc (k - N) k)) :
      Module.Projective R (Fin (P.rank j) → laurentTerm R N (P.deg j) (k - j)) :=
    finitePi_projective (fun _ : Fin (P.rank j) => laurentTerm R N (P.deg j) (k - j))
  letI : Module.Projective R (TotDegreeWindow P k) := finitePi_projective _
  exact Module.Projective.of_split (totWindowRestrict P k) (totWindowExtend P k)
    (totWindowExtend_restrict P k)

variable (R) (N) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- The actual, untruncated S3B Laurent total has projective terms. -/
theorem s3bTotalCech_projective (k : ℤ) :
    CategoryTheory.Projective ((s3bTotalCech R N F hN).X k) := by
  change CategoryTheory.Projective
    (ModuleCat.of R (totTerm (s3bPolyData R N F hN) (allSlots (s3bPolyData R N F hN)) k))
  infer_instance

/-- All S3B columns are nonpositive, and all Čech degrees are at most `N`. -/
theorem s3bTotalCech_isStrictlyLE : (s3bTotalCech R N F hN).IsStrictlyLE (N : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro k hk
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro x
  apply Subtype.ext
  funext j l
  by_cases hl : l < s3bRank R N F j
  · have hj : j ≤ 0 := by
      by_contra hj
      simp [s3bRank, hj] at hl
    exact eq_zero_of_mem_laurentTerm_gt ((x.property j l).1 hl) (by omega)
  · exact (x.property j l).2 hl

/-- The genuine S3B Laurent resolution total is K-projective over the base ring. -/
theorem s3bTotalCech_isKProjective : (s3bTotalCech R N F hN).IsKProjective := by
  letI := s3bTotalCech_isStrictlyLE R N F hN
  letI (k : ℤ) := s3bTotalCech_projective R N F hN k
  exact CochainComplex.isKProjective_of_projective (s3bTotalCech R N F hN) N

end ArithCoh.PNSerre
