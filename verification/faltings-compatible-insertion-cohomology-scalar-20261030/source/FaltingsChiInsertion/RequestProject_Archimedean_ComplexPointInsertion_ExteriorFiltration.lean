module

public import FaltingsChiInsertion.RequestProject_Archimedean_ComplexPointInsertion_ExteriorExactRows
public import FaltingsChiInsertion.RequestProject_Archimedean_ComplexPointInsertion_ExteriorContraction
public import FaltingsChiInsertion.RequestProject_DRR_InsertionMaps_Filtration

/-!
# Direct exterior filtration for the fixed-pair insertion preparation

UNCOMPILED SOURCE-ONLY PREPARATION. This file has not been elaborated or built.
It is an internal helper for the actual two-insertion determinant endpoint.

The row maps below are the existing `rowExterior` maps. The proof compares their
ordered adapted bases using the original `FiltrationSquare.split_square`.
Only an equality of finite index lengths is inserted; no lattice-conjugate
determinant map or determinant-compatibility hypothesis is used.

The coordinate helper proves the explicit middle-block sign in the six-row
comparison below. Its only compatibility input is the actual vector-space
splitting square; no determinant compatibility is assumed.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open ArithCoh.FiniteHermitian
open ArithCoh.SerreLambda
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean.ComplexPointInsertion

section TopGenerators

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/- The length of an actual finite basis is the finrank. -/
theorem basisLength_eq_finrank {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) :
    n = Module.finrank ℂ V := by
  simpa only [Fintype.card_fin] using
    (Module.finrank_eq_card_basis b).symm

/- An arbitrary finite ordered basis gives a vector in the actual top exterior
power, with only the canonical equality of degrees inserted. -/
def topDetVector {n : ℕ} (b : Module.Basis (Fin n) ℂ V) :
    TopExterior V :=
  exteriorDegreeCongr V (basisLength_eq_finrank b) (detVector b)

@[simp]
theorem topDetVector_finrank
    (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) :
    topDetVector b = detVector b := by
  rfl

/- Reindexing by an equality of lengths does not permute the ordered generator
and therefore contributes no scalar. -/
theorem topDetVector_reindex_finCongr {n m : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (h : n = m) :
    topDetVector (b.reindex (finCongr h)) = topDetVector b := by
  subst m
  simp only [finCongr_refl, Module.Basis.reindex_refl]

/- The ordered top generator spans the actual top exterior power. -/
theorem topDetVector_spans {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (x : TopExterior V) :
    ∃ r : ℂ, r • topDetVector b = x := by
  have hn := basisLength_eq_finrank b
  subst n
  exact ⟨detCoordinate b x, detVector_reconstruct b x⟩

/- Equality on the actual ordered top generator determines a linear map. -/
theorem topDetVector_linearMap_ext
    {W : Type*} [AddCommMonoid W] [Module ℂ W] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V)
    {f g : TopExterior V →ₗ[ℂ] W}
    (h : f (topDetVector b) = g (topDetVector b)) : f = g := by
  have hn := basisLength_eq_finrank b
  subst n
  apply detExterior_linearMap_ext b
  simpa only [topDetVector_finrank] using h

/- Coordinate change for an actual mapped exterior generator, with the finite
index equality displayed. This does not define a replacement determinant map. -/
theorem topDetVector_map_coordinates
    {W : Type*} [AddCommGroup W] [Module ℂ W] {m n : ℕ}
    (a : Module.Basis (Fin m) ℂ V)
    (b : Module.Basis (Fin n) ℂ W)
    (h : m = n) (e : V ≃ₗ[ℂ] W) :
    topDetVector (a.map e) =
      determinantScalar (a.reindex (finCongr h)) b e • topDetVector b := by
  subst n
  simp only [finCongr_refl, Module.Basis.reindex_refl]
  unfold topDetVector
  rw [detVector_change b (a.map e), map_smul]
  rfl

end TopGenerators

section OrderedBasisMaps

variable {A B C D : Type*}
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D]
  {n m : ℕ}

theorem orderedSumBasis_map_left_apply
    (a : Module.Basis (Fin n) ℂ A)
    (c : Module.Basis (Fin m) ℂ C)
    (p : A ≃ₗ[ℂ] B) (i : Fin (n + m)) :
    orderedSumBasis (a.map p) c i =
      (p.prodCongr (LinearEquiv.refl ℂ C)) (orderedSumBasis a c i) := by
  induction i using Fin.addCases <;>
    simp only [orderedSumBasis_castAdd, orderedSumBasis_natAdd,
      Module.Basis.map_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, map_zero]

theorem orderedSumBasis_map_right_apply
    (a : Module.Basis (Fin n) ℂ A)
    (c : Module.Basis (Fin m) ℂ C)
    (p : C ≃ₗ[ℂ] D) (i : Fin (n + m)) :
    orderedSumBasis a (c.map p) i =
      ((LinearEquiv.refl ℂ A).prodCongr p) (orderedSumBasis a c i) := by
  induction i using Fin.addCases <;>
    simp only [orderedSumBasis_castAdd, orderedSumBasis_natAdd,
      Module.Basis.map_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, map_zero]

end OrderedBasisMaps

section RowTopGenerators

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [FiniteDimensional ℂ A]
  [FiniteDimensional ℂ B]
  [FiniteDimensional ℂ C]

/- The actual rowExterior sends any two ordered top generators to the ordered
adapted basis formed from the original injection and quotient lifts. -/
omit [FiniteDimensional ℂ B] in
theorem rowExterior_topDetVector
    (P : ExactRow ℂ A B C)
    {n m : ℕ}
    (a : Module.Basis (Fin n) ℂ A)
    (c : Module.Basis (Fin m) ℂ C)
    (s : P.Section) :
    rowExterior P (topDetVector a ⊗ₜ[ℂ] topDetVector c) =
      topDetVector ((orderedSumBasis a c).map (P.split s)) := by
  have hn := basisLength_eq_finrank a
  have hm := basisLength_eq_finrank c
  subst n
  subst m
  rw [topDetVector_finrank, topDetVector_finrank,
    rowExterior_eq P a c s, LinearEquiv.trans_apply,
    rowExteriorOfBases_detVector]
  rfl

end RowTopGenerators

section FiltrationBases

variable {A B C D E F : Type*}
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D]
  [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]
  {P : ExactRow ℂ A B C}
  {Q : ExactRow ℂ B D E}
  {U : ExactRow ℂ C F E}
  {V : ExactRow ℂ A D F}

/- The two final adapted bases agree, retaining the order A, C, E.
The only index change is the equality (n + m) + r = n + (m + r). -/
theorem filtration_adaptedBasis
    (H : FiltrationSquare P Q U V)
    {n m r : ℕ}
    (a : Module.Basis (Fin n) ℂ A)
    (c : Module.Basis (Fin m) ℂ C)
    (e : Module.Basis (Fin r) ℂ E)
    (s : P.Section) (t : Q.Section) :
    (((orderedSumBasis
        ((orderedSumBasis a c).map (P.split s)) e).map (Q.split t)).reindex
      (finCongr (Nat.add_assoc n m r))) =
      (orderedSumBasis a
        ((orderedSumBasis c e).map (U.split (H.quotientSection t)))).map
          (V.split (H.totalSection s t)) := by
  apply DFunLike.ext
  intro i
  simp only [Module.Basis.reindex_apply, Module.Basis.map_apply]
  change
    Q.split t
        (orderedSumBasis ((orderedSumBasis a c).map (P.split s)) e
          ((finCongr (Nat.add_assoc n m r)).symm i)) =
      V.split (H.totalSection s t)
        (orderedSumBasis a
          ((orderedSumBasis c e).map (U.split (H.quotientSection t))) i)
  rw [orderedSumBasis_map_left_apply, orderedSumBasis_map_right_apply]
  have ha := DFunLike.congr_fun
    (ArithCoh.SerreLambda.finProdBasis_assoc a c e) i
  simp only [Module.Basis.map_apply, Module.Basis.reindex_apply] at ha
  change
    LinearEquiv.prodAssoc ℂ A C E
        (orderedSumBasis (orderedSumBasis a c) e
          ((finCongr (Nat.add_assoc n m r)).symm i)) =
      orderedSumBasis a (orderedSumBasis c e) i at ha
  have hs := LinearEquiv.congr_fun (H.split_square s t)
    (orderedSumBasis (orderedSumBasis a c) e
      ((finCongr (Nat.add_assoc n m r)).symm i))
  simp only [LinearEquiv.trans_apply] at hs
  rw [ha] at hs
  exact hs

end FiltrationBases

section ExteriorFiltration

variable {A B C D E F : Type*}
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D]
  [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ A]
  [FiniteDimensional ℂ B]
  [FiniteDimensional ℂ C]
  [FiniteDimensional ℂ D]
  [FiniteDimensional ℂ E]
  [FiniteDimensional ℂ F]
  {P : ExactRow ℂ A B C}
  {Q : ExactRow ℂ B D E}
  {U : ExactRow ℂ C F E}
  {V : ExactRow ℂ A D F}

/- Direct filtration coherence of the actual exterior row maps.
The tensor convention is ordinary, with the ordered factors A, C, E. -/
omit [FiniteDimensional ℂ D] in
theorem rowExterior_filtration
    (H : FiltrationSquare P Q U V) :
    ((rowExterior P).rTensor (TopExterior E)).trans (rowExterior Q) =
      (TensorProduct.assoc ℂ (TopExterior A) (TopExterior C) (TopExterior E)).trans
        (((rowExterior U).lTensor (TopExterior A)).trans (rowExterior V)) := by
  let a := Module.finBasis ℂ A
  let c := Module.finBasis ℂ C
  let e := Module.finBasis ℂ E
  let s := P.chooseSection
  let t := Q.chooseSection
  let L := ((rowExterior P).rTensor (TopExterior E)).trans (rowExterior Q)
  let R :=
    (TensorProduct.assoc ℂ (TopExterior A) (TopExterior C) (TopExterior E)).trans
      (((rowExterior U).lTensor (TopExterior A)).trans (rowExterior V))
  have hgen :
      L ((topDetVector a ⊗ₜ[ℂ] topDetVector c) ⊗ₜ[ℂ] topDetVector e) =
        R ((topDetVector a ⊗ₜ[ℂ] topDetVector c) ⊗ₜ[ℂ] topDetVector e) := by
    change
      rowExterior Q
          (rowExterior P (topDetVector a ⊗ₜ[ℂ] topDetVector c) ⊗ₜ[ℂ]
            topDetVector e) =
        rowExterior V
          (topDetVector a ⊗ₜ[ℂ]
            rowExterior U (topDetVector c ⊗ₜ[ℂ] topDetVector e))
    rw [rowExterior_topDetVector P a c s,
      rowExterior_topDetVector Q
        ((orderedSumBasis a c).map (P.split s)) e t,
      rowExterior_topDetVector U c e (H.quotientSection t),
      rowExterior_topDetVector V a
        ((orderedSumBasis c e).map (U.split (H.quotientSection t)))
        (H.totalSection s t)]
    exact
      (topDetVector_reindex_finCongr
        ((orderedSumBasis
          ((orderedSumBasis a c).map (P.split s)) e).map (Q.split t))
        (Nat.add_assoc (Module.finrank ℂ A) (Module.finrank ℂ C)
          (Module.finrank ℂ E))).symm.trans
        (congrArg topDetVector (filtration_adaptedBasis H a c e s t))
  change L = R
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext_threefold
  intro x y z
  change L ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = R ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
  rw [← detVector_reconstruct a x,
    ← detVector_reconstruct c y,
    ← detVector_reconstruct e z]
  simpa only [topDetVector_finrank, TensorProduct.smul_tmul_smul,
    LinearEquiv.map_smul] using
    congrArg
      (fun v : TopExterior D =>
        ((detCoordinate a x * detCoordinate c y) * detCoordinate e z) • v)
      hgen

end ExteriorFiltration


/- This equality changes only the length index, not the order of a basis. -/
theorem middleFourDimension (m n r s : ℕ) :
    (m + n) + (r + s) = (m + r) + (n + s) :=
  (Nat.add_assoc (m + n) r s).symm.trans
    ((congrArg (fun t => t + s) (Nat.add_right_comm m n r)).trans
      (Nat.add_assoc (m + r) n s))

section MiddleFourCoordinates

variable {A B C D : Type*}
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D]
  {m n r s : ℕ}

/- The actual middle-block exchange has the explicit exterior sign. -/
theorem determinantScalar_fin_middleFourSwap
    (a : Module.Basis (Fin m) ℂ A)
    (b : Module.Basis (Fin n) ℂ B)
    (c : Module.Basis (Fin r) ℂ C)
    (d : Module.Basis (Fin s) ℂ D) :
    determinantScalar
      ((finProdBasis (finProdBasis a b) (finProdBasis c d)).reindex
        (finCongr (middleFourDimension m n r s)))
      (finProdBasis (finProdBasis a c) (finProdBasis b d))
      (LinearEquiv.prodProdProdComm ℂ A B C D) =
        (-1 : ℂ) ^ (n * r) := by
  have hp :
      LinearEquiv.prodProdProdComm ℂ A B C D =
        (LinearEquiv.prodAssoc ℂ (A × B) C D).symm.trans
          (((lastTwoSwap (R := ℂ) (A := A) (B := B) (C := C)).prodCongr
              (LinearEquiv.refl ℂ D)).trans
            (LinearEquiv.prodAssoc ℂ (A × C) B D)) := by
    apply LinearEquiv.ext
    rintro ⟨⟨x, y⟩, ⟨z, w⟩⟩
    rfl

  rw [hp,
    determinantScalar_fin_trans
      (finProdBasis (finProdBasis a b) (finProdBasis c d))
      (finProdBasis (finProdBasis (finProdBasis a b) c) d)
      (finProdBasis (finProdBasis a c) (finProdBasis b d))
      (Nat.add_assoc (m + n) r s).symm
      ((congrArg (fun t => t + s) (Nat.add_right_comm m n r)).trans
        (Nat.add_assoc (m + r) n s)),
    determinantScalar_fin_trans
      (finProdBasis (finProdBasis (finProdBasis a b) c) d)
      (finProdBasis (finProdBasis (finProdBasis a c) b) d)
      (finProdBasis (finProdBasis a c) (finProdBasis b d))
      (congrArg (fun t => t + s) (Nat.add_right_comm m n r))
      (Nat.add_assoc (m + r) n s),
    determinantScalar_fin_assoc_symm (finProdBasis a b) c d,
    determinantScalar_fin_assoc (finProdBasis a c) b d,
    determinantScalar_fin_prod
      (finProdBasis (finProdBasis a b) c) d
      (finProdBasis (finProdBasis a c) b) d
      (Nat.add_right_comm m n r) rfl,
    determinantScalar_fin_lastTwoSwap]
  simp

end MiddleFourCoordinates

section MappedOrderedBases

variable {A B C D V : Type*}
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D]
  [AddCommGroup V] [Module ℂ V]
  {m n : ℕ}

/- Flatten the two actual split maps before applying the last split. -/
theorem orderedSumBasis_map_prod_trans
    (a : Module.Basis (Fin m) ℂ A)
    (b : Module.Basis (Fin n) ℂ B)
    (p : A ≃ₗ[ℂ] C) (q : B ≃ₗ[ℂ] D)
    (v : (C × D) ≃ₗ[ℂ] V) :
    (orderedSumBasis (a.map p) (b.map q)).map v =
      (orderedSumBasis a b).map ((p.prodCongr q).trans v) := by
  apply DFunLike.ext
  intro i
  induction i using Fin.addCases <;>
    simp only [Module.Basis.map_apply,
      orderedSumBasis_castAdd, orderedSumBasis_natAdd,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, map_zero]

end MappedOrderedBases

section MiddleExteriorSquare

variable {K₁ R₁ K₂ R₂ Q₁ Q₂ KT RT QT : Type*}
  [AddCommGroup K₁] [Module ℂ K₁] [FiniteDimensional ℂ K₁]
  [AddCommGroup R₁] [Module ℂ R₁] [FiniteDimensional ℂ R₁]
  [AddCommGroup K₂] [Module ℂ K₂] [FiniteDimensional ℂ K₂]
  [AddCommGroup R₂] [Module ℂ R₂] [FiniteDimensional ℂ R₂]
  [AddCommGroup Q₁] [Module ℂ Q₁] [FiniteDimensional ℂ Q₁]
  [AddCommGroup Q₂] [Module ℂ Q₂] [FiniteDimensional ℂ Q₂]
  [AddCommGroup KT] [Module ℂ KT] [FiniteDimensional ℂ KT]
  [AddCommGroup RT] [Module ℂ RT] [FiniteDimensional ℂ RT]
  [AddCommGroup QT] [Module ℂ QT] [FiniteDimensional ℂ QT]

/- Actual exterior row maps for the six-row middle square.

The only compatibility hypothesis is the original splitting square.
No exterior or determinant compatibility is assumed. -/
omit [FiniteDimensional ℂ QT] in
theorem rowExterior_middle_square
    (E : ExactRow ℂ Q₁ QT Q₂)
    (M₁ : ExactRow ℂ K₁ Q₁ R₁)
    (M₂ : ExactRow ℂ K₂ Q₂ R₂)
    (K : ExactRow ℂ K₁ KT K₂)
    (R : ExactRow ℂ R₁ RT R₂)
    (MT : ExactRow ℂ KT QT RT)
    (sE : E.Section)
    (s₁ : M₁.Section) (s₂ : M₂.Section)
    (sK : K.Section) (sR : R.Section)
    (sT : MT.Section)
    (hSquare :
      ((M₁.split s₁).prodCongr (M₂.split s₂)).trans (E.split sE) =
        (LinearEquiv.prodProdProdComm ℂ K₁ R₁ K₂ R₂).trans
          (((K.split sK).prodCongr (R.split sR)).trans (MT.split sT)))
    (k₁ : TopExterior K₁) (r₁ : TopExterior R₁)
    (k₂ : TopExterior K₂) (r₂ : TopExterior R₂) :
    rowExterior MT
        (rowExterior K (k₁ ⊗ₜ[ℂ] k₂) ⊗ₜ[ℂ]
          rowExterior R (r₁ ⊗ₜ[ℂ] r₂)) =
      (-1 : ℂ) ^ (Module.finrank ℂ R₁ * Module.finrank ℂ K₂) •
        rowExterior E
          (rowExterior M₁ (k₁ ⊗ₜ[ℂ] r₁) ⊗ₜ[ℂ]
            rowExterior M₂ (k₂ ⊗ₜ[ℂ] r₂)) := by
  let a := Module.finBasis ℂ K₁
  let b := Module.finBasis ℂ R₁
  let c := Module.finBasis ℂ K₂
  let d := Module.finBasis ℂ R₂

  let ε : ℂ :=
    (-1 : ℂ) ^ (Module.finrank ℂ R₁ * Module.finrank ℂ K₂)

  let bF :=
    orderedSumBasis (orderedSumBasis a b) (orderedSumBasis c d)
  let bT :=
    orderedSumBasis (orderedSumBasis a c) (orderedSumBasis b d)

  let p :
      ((K₁ × R₁) × (K₂ × R₂)) ≃ₗ[ℂ]
        ((K₁ × K₂) × (R₁ × R₂)) :=
    LinearEquiv.prodProdProdComm ℂ K₁ R₁ K₂ R₂

  let f : ((K₁ × R₁) × (K₂ × R₂)) ≃ₗ[ℂ] QT :=
    ((M₁.split s₁).prodCongr (M₂.split s₂)).trans (E.split sE)

  let g : ((K₁ × K₂) × (R₁ × R₂)) ≃ₗ[ℂ] QT :=
    ((K.split sK).prodCongr (R.split sR)).trans (MT.split sT)

  let hdim :
      (Module.finrank ℂ K₁ + Module.finrank ℂ R₁) +
          (Module.finrank ℂ K₂ + Module.finrank ℂ R₂) =
        (Module.finrank ℂ K₁ + Module.finrank ℂ K₂) +
          (Module.finrank ℂ R₁ + Module.finrank ℂ R₂) :=
    middleFourDimension
      (Module.finrank ℂ K₁) (Module.finrank ℂ R₁)
      (Module.finrank ℂ K₂) (Module.finrank ℂ R₂)

  have hfg : f = p.trans g := hSquare

  have hsign :
      determinantScalar (bF.reindex (finCongr hdim)) bT p = ε := by
    simpa only [bF, bT, p, ε, orderedSumBasis, finProdBasis] using
      (determinantScalar_fin_middleFourSwap a b c d)

  have hcoord :
      determinantScalar (bF.reindex (finCongr hdim))
          (bT.map g) f = ε := by
    rw [hfg,
      determinantScalar_fin_trans bF bT (bT.map g) hdim rfl p g]
    simpa only [finCongr_refl, Module.Basis.reindex_refl,
      determinantScalar_map_basis, one_mul] using hsign

  have hmap :
      topDetVector (bF.map f) = ε • topDetVector (bT.map g) := by
    simpa only [hcoord] using
      (topDetVector_map_coordinates bF (bT.map g) hdim f)

  have hε : ε * ε = 1 := by
    dsimp [ε]
    rw [← mul_pow]
    simp

  have htop :
      topDetVector (bT.map g) = ε • topDetVector (bF.map f) := by
    rw [hmap, smul_smul, hε, one_smul]

  have hgen :
      rowExterior MT
          (rowExterior K (topDetVector a ⊗ₜ[ℂ] topDetVector c) ⊗ₜ[ℂ]
            rowExterior R (topDetVector b ⊗ₜ[ℂ] topDetVector d)) =
        ε • rowExterior E
          (rowExterior M₁ (topDetVector a ⊗ₜ[ℂ] topDetVector b) ⊗ₜ[ℂ]
            rowExterior M₂ (topDetVector c ⊗ₜ[ℂ] topDetVector d)) := by
    rw [rowExterior_topDetVector K a c sK,
      rowExterior_topDetVector R b d sR,
      rowExterior_topDetVector MT
        ((orderedSumBasis a c).map (K.split sK))
        ((orderedSumBasis b d).map (R.split sR)) sT,
      rowExterior_topDetVector M₁ a b s₁,
      rowExterior_topDetVector M₂ c d s₂,
      rowExterior_topDetVector E
        ((orderedSumBasis a b).map (M₁.split s₁))
        ((orderedSumBasis c d).map (M₂.split s₂)) sE]
    simp only [orderedSumBasis_map_prod_trans]
    exact htop

  simp only [topDetVector_finrank] at hgen

  rw [← detVector_reconstruct a k₁,
    ← detVector_reconstruct b r₁,
    ← detVector_reconstruct c k₂,
    ← detVector_reconstruct d r₂]
  simp only [TensorProduct.smul_tmul_smul, map_smul, smul_smul]
  rw [hgen]
  simp only [smul_smul]
  congr 1
  dsimp [ε]
  ac_rfl

/- The explicit crossing coefficient has absolute value one. -/
omit [FiniteDimensional ℂ R₁] [FiniteDimensional ℂ K₂] in
theorem norm_middle_crossing_scalar :
    ‖(-1 : ℂ) ^
        (Module.finrank ℂ R₁ * Module.finrank ℂ K₂)‖ = 1 := by
  simp only [norm_pow, norm_neg, norm_one, one_pow]

end MiddleExteriorSquare

end ArithCoh.Archimedean.ComplexPointInsertion
