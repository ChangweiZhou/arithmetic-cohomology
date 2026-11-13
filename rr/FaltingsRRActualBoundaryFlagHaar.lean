import RequestProject.Faltings.OriginalSupportedQuotientHaarDeterminant
import RequestProject.SerreLambda.IntegralDualDeterminant

/- 
Carrier-only generalization of the existing supported-Q coordinate-flag Haar
proofs. The old geometric receiver is replaced solely by a finite projective
O_K-module M and its retained determinant datum p. The coordinate flag,
actual ideal images, integral projective sections, ideal frames, real
Jacobians, plain product Haar measure and all induction bodies are retained.
This gives the arithmetic norm readback needed for the literal boundary
inclusion; it does not assert the vertical canonical correction.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Matrix BigOperators Classical nonZeroDivisors
local macro "boundaryFlagProduct%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.ActualArithmeticChiCochainHaar
    `ArithCoh.Faltings.ActualRR.cochain_covolume_prod)
namespace ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag

section TopLattice
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)

abbrev carrierMixedSpace := Fin p.rank → mixedEmbedding.mixedSpace K

def carrierCoordinateVector : M →ₗ[𝓞 K] Fin p.rank →₀ K :=
  (p.basis.repr.toLinearMap.restrictScalars (𝓞 K)).comp
    (TensorProduct.mk (𝓞 K) K M 1)

def carrierMixedMap : M →ₗ[ℤ] carrierMixedSpace M p :=
  LinearMap.pi fun j => (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
    ((((Finsupp.lapply j).comp p.basis.repr.toLinearMap).restrictScalars ℤ).comp
      ((TensorProduct.mk (𝓞 K) K M 1).restrictScalars ℤ))

def carrierMixedLattice : Submodule ℤ (carrierMixedSpace M p) :=
  LinearMap.range (carrierMixedMap M p)

private theorem carrierMixedMap_apply (x : M) (i : Fin p.rank) :
    carrierMixedMap M p x i = mixedEmbedding K (p.basis.repr ((1 : K) ⊗ₜ[𝓞 K] x) i) := rfl
private theorem carrierCoordinate_apply (x : M) (i : Fin p.rank) :
    carrierCoordinateVector M p x i = p.basis.repr ((1 : K) ⊗ₜ[𝓞 K] x) i := rfl
/-- A common denominator is derived from finite generation of the actual
cohomology module. It is not assumed as part of its real realization. -/
private theorem carrierMixedDenominator :
    ∃ a : (𝓞 K)⁰, ∀ x i, IsLocalization.IsInteger (𝓞 K)
      ((a : 𝓞 K) • carrierCoordinateVector M p x i) := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := 𝓞 K)
    (M := M)
  let coordinates : Fin n × Fin p.rank → K :=
    fun ij => carrierCoordinateVector M p (s ij.1) ij.2
  have hdenominator : ∃ a : (𝓞 K)⁰, ∀ ij : Fin n × Fin p.rank,
      IsLocalization.IsInteger (𝓞 K) ((a : 𝓞 K) • coordinates ij) :=
    IsLocalization.exist_integer_multiples_of_finite
      (R := 𝓞 K) (S := K) (𝓞 K)⁰ coordinates
  obtain ⟨a, ha⟩ := hdenominator
  refine ⟨a, fun x i => ?_⟩
  have hx : x ∈ Submodule.span (𝓞 K) (Set.range s) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ha (j, i)
  | zero => simpa using (IsLocalization.isInteger_zero (R := 𝓞 K) (S := K))
  | add x y _ _ hx hy =>
    simpa only [map_add, Finsupp.add_apply, smul_add] using
      IsLocalization.isInteger_add hx hy
  | smul r x _ hx =>
    simpa only [map_smul, Finsupp.smul_apply, smul_comm (a : 𝓞 K) r] using
      (IsLocalization.isInteger_smul (a := r) hx)

/-- Discreteness of the literal mixed image follows by embedding it into
a finite product of the ordinary integer lattices after clearing that denominator. -/
private theorem carrierMixedLattice_discrete :
    DiscreteTopology (carrierMixedLattice M p) := by
  classical
  obtain ⟨a, ha⟩ := carrierMixedDenominator M p
  have haK : algebraMap (𝓞 K) K (a : 𝓞 K) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
  let u : (mixedEmbedding.mixedSpace K)ˣ :=
    Units.map (mixedEmbedding K).toMonoidHom
      (Units.mk0 (algebraMap (𝓞 K) K (a : 𝓞 K)) haK)
  have hmem (x : carrierMixedLattice M p) (i) :
      (u : mixedEmbedding.mixedSpace K) * (x : carrierMixedSpace M p) i ∈
        mixedEmbedding.integerLattice K := by
    obtain ⟨y, hy⟩ := x.2
    obtain ⟨r, hr⟩ := ha y i
    refine ⟨r, ?_⟩
    change mixedEmbedding K (algebraMap (𝓞 K) K r) = _
    rw [hr, Algebra.smul_def, map_mul]
    simpa [u, carrierMixedMap_apply, carrierCoordinate_apply] using
      congrArg ((u : mixedEmbedding.mixedSpace K) * ·) (congrFun hy i)
  let f : carrierMixedLattice M p →
      (Fin (p.rank) → mixedEmbedding.integerLattice K) :=
    fun x i => ⟨(u : mixedEmbedding.mixedSpace K) * (x : carrierMixedSpace M p) i,
      hmem x i⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply continuous_pi
    intro i
    exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  · intro x y h
    apply Subtype.ext
    funext i
    exact u.isUnit.mul_left_cancel (congrArg Subtype.val (congrFun h i))

/-- Fullness is proved from denominators of the actual generic basis vectors.
Each component uses a scaled integer basis, so the argument works in all ranks. -/
private theorem carrierMixedLattice_span :
    Submodule.span ℝ (SetLike.coe (carrierMixedLattice M p) : Set (carrierMixedSpace M p)) = ⊤ := by
  classical
  let g := TensorProduct.mk (𝓞 K) K (M) 1
  choose z hz using fun i : Fin (p.rank) =>
    IsLocalizedModule.surj (𝓞 K)⁰ g (p.basis i)
  let u (i : Fin (p.rank)) : (mixedEmbedding.mixedSpace K)ˣ :=
    Units.map (mixedEmbedding K).toMonoidHom
      (Units.mk0 (algebraMap (𝓞 K) K ((z i).2 : 𝓞 K))
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (z i).2.2))
  let b := Pi.basis fun i => (mixedEmbedding.latticeBasis K).map
    ((LinearEquiv.smulOfUnit (M := mixedEmbedding.mixedSpace K) (u i)).restrictScalars ℝ)
  have hcoord (i k : Fin (p.rank)) :
      carrierCoordinateVector M p (z i).1 k =
        ((z i).2 : 𝓞 K) • (Finsupp.single i (1 : K)) k := by
    have h := congrArg (fun v => (p.basis).repr v k) (hz i)
    change (p.basis).repr
      ((1 : K) ⊗ₜ[𝓞 K] (z i).1) k = _
    calc
      _ = (p.basis).repr
          (((z i).2 : 𝓞 K) • p.basis i) k := by
        simpa only [g, Submonoid.smul_def] using h.symm
      _ = (((z i).2 : 𝓞 K) •
          (p.basis).repr
            (p.basis i)) k :=
        congrArg (fun v => v k)
          (((p.basis).repr.toLinearMap.restrictScalars
            (𝓞 K)).map_smul ((z i).2 : 𝓞 K)
              (p.basis i))
      _ = _ := by rw [Basis.repr_self, Finsupp.smul_apply]
  have hb : Set.range b ⊆ (SetLike.coe (carrierMixedLattice M p) : Set (carrierMixedSpace M p)) := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨(Module.Free.chooseBasis ℤ (𝓞 K) j) • (z i).1, ?_⟩
    funext k
    change mixedEmbedding K
      (carrierCoordinateVector M p
        ((Module.Free.chooseBasis ℤ (𝓞 K) j) • (z i).1) k) = _
    rw [map_smul, Finsupp.smul_apply, hcoord]
    by_cases hik : i = k
    · subst k
      simp [b, u, Pi.basis_apply, Basis.map_apply, Finsupp.single_apply,
        Algebra.smul_def, map_mul, mixedEmbedding.latticeBasis_apply,
        integralBasis_apply, mul_comm]
      -- smulOfUnit is multiplication by this same embedded unit, and
      -- RingOfIntegers.basis is definitionally the retained chooseBasis.
      change mixedEmbedding K (algebraMap (𝓞 K) K ((z i).2 : 𝓞 K)) *
          mixedEmbedding K (algebraMap (𝓞 K) K (Module.Free.chooseBasis ℤ (𝓞 K) j)) =
        (u i : mixedEmbedding.mixedSpace K) *
          mixedEmbedding K (algebraMap (𝓞 K) K (Module.Free.chooseBasis ℤ (𝓞 K) j))
      rfl
    · simp [b, u, Pi.basis_apply, Finsupp.single_apply, hik]
  exact top_le_iff.mp (by
    rw [← b.span_eq]
    exact Submodule.span_mono hb)

private instance carrierMixedLattice_isDiscrete :
    DiscreteTopology (carrierMixedLattice M p) :=
  carrierMixedLattice_discrete M p

private instance carrierMixedLattice_isZLattice :
    IsZLattice ℝ (E := carrierMixedSpace M p)
      (carrierMixedLattice M p) where
  span_top := carrierMixedLattice_span M p


instance carrierMixed_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (carrierMixedSpace M p)) := by
  exact @Measure.pi.isAddHaarMeasure (Fin p.rank)
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
end TopLattice

-- Existing owner: OriginalSupportedQuotientCoordinateFlag.lean; carrier-only parameter substitution.
section Owner0
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


private abbrev carrierCoordinateIndex :=
  Fin (p).rank

/-- A coordinate of the literal integral-to-generic map, in retained bQ. -/
def carrierCoordinate (i : carrierCoordinateIndex M p) :
    M →ₗ[𝓞 K] K :=
  ((((Finsupp.lapply i).comp
      (p).basis.repr.toLinearMap).restrictScalars (𝓞 K))).comp
    (TensorProduct.mk (𝓞 K) K (M) 1)

/-- Integral sections whose retained generic coordinates vanish at and above n. -/
def carrierCoordinateFlag (n : ℕ) :
    Submodule (𝓞 K) (M) where
  carrier := {x | ∀ i : carrierCoordinateIndex M p,
    n ≤ i.val → carrierCoordinate M p i x = 0}
  zero_mem' := by intro i _; exact (carrierCoordinate M p i).map_zero
  add_mem' := by
    intro x y hx hy i hi
    rw [(carrierCoordinate M p i).map_add, hx i hi, hy i hi, zero_add]
  smul_mem' := by
    intro r x hx i hi
    rw [(carrierCoordinate M p i).map_smul, hx i hi, smul_zero]

private theorem carrierCoordinateFlag_le (n : ℕ) :
    carrierCoordinateFlag M p n ≤
      carrierCoordinateFlag M p (n + 1) := by
  intro x hx i hi
  exact hx i (by omega)

private def carrierFlagCoordinate
    (i : carrierCoordinateIndex M p) :
    carrierCoordinateFlag M p (i.val + 1) →ₗ[𝓞 K] K :=
  (carrierCoordinate M p i).comp
    (carrierCoordinateFlag M p (i.val + 1)).subtype

/-- The actual last-coordinate image, not a principal ideal chosen in its class. -/
def carrierFlagIdeal (i : carrierCoordinateIndex M p) :
    Submodule (𝓞 K) K := LinearMap.range (carrierFlagCoordinate M p i)

/-- The exact adjacent coordinate-flag row on the original Q carrier. -/
def carrierFlagRow (i : carrierCoordinateIndex M p) :
    ExactRow (𝓞 K) (carrierCoordinateFlag M p i.val)
      (carrierCoordinateFlag M p (i.val + 1))
      (carrierFlagIdeal M p i) where
  i := Submodule.inclusion (carrierCoordinateFlag_le M p i.val)
  q := (carrierFlagCoordinate M p i).rangeRestrict
  injective := Submodule.inclusion_injective
    (carrierCoordinateFlag_le M p i.val)
  surjective := (carrierFlagCoordinate M p i).surjective_rangeRestrict
  exact := by
    intro x
    constructor
    · intro hx
      have hxi : carrierCoordinate M p i x.val = 0 :=
        congrArg Subtype.val hx
      refine ⟨⟨x.val, ?_⟩, Subtype.ext rfl⟩
      intro j hj
      by_cases hji : j = i
      · subst j; exact hxi
      · exact x.property j (by
          have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
          omega)
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      exact y.property i (le_refl _)

/-- Its section comes from the existing finite-presentation/projectivity
construction on this actual fractional-ideal image. No split is supplied. -/
def carrierFlagSection (i : carrierCoordinateIndex M p) :
    (carrierFlagRow M p i).Section := by
  letI : Module.Finite (𝓞 K) (carrierFlagIdeal M p i) :=
    Module.Finite.range (carrierFlagCoordinate M p i)
  letI : Module.FinitePresentation (𝓞 K) (carrierFlagIdeal M p i) :=
    Module.finitePresentation_of_finite (𝓞 K) _
  letI : Module.Projective (𝓞 K) (carrierFlagIdeal M p i) :=
    Module.Flat.projective_of_finitePresentation
  exact (carrierFlagRow M p i).chooseSection


end Owner0

-- Existing owner: OriginalSupportedQuotientFlagIdeal.lean; carrier-only parameter substitution.
section Owner1
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


/-- Clearing one retained coordinate vector gives an actual integral section. -/
theorem carrierCoordinate_denominator
    (i : Fin (p).rank) :
    ∃ (x : M) (a : (𝓞 K)⁰),
      ∀ j : Fin (p).rank,
        carrierCoordinate M p j x =
          (a : 𝓞 K) • (Finsupp.single i (1 : K)) j := by
  let g := TensorProduct.mk (𝓞 K) K (M) 1
  let b := (p).basis
  obtain ⟨z, hz⟩ := IsLocalizedModule.surj (𝓞 K)⁰ g (b i)
  refine ⟨z.1, z.2, ?_⟩
  intro j
  have h := congrArg (fun v => b.repr v j) hz
  change b.repr ((1 : K) ⊗ₜ[𝓞 K] z.1) j = _
  calc
    _ = b.repr (((z.2 : (𝓞 K)⁰) : 𝓞 K) • b i) j := by
      simpa only [g, Submonoid.smul_def] using h.symm
    _ = (((z.2 : (𝓞 K)⁰) : 𝓞 K) • b.repr (b i)) j :=
      congrArg (fun v => v j)
        ((b.repr.toLinearMap.restrictScalars (𝓞 K)).map_smul (z.2 : 𝓞 K) (b i))
    _ = _ := by rw [Basis.repr_self, Finsupp.smul_apply]

/-- The last-coordinate ideal in this actual adjacent row cannot vanish. -/
theorem carrierFlagIdeal_ne_bot
    (i : Fin (p).rank) :
    carrierFlagIdeal M p i ≠ ⊥ := by
  obtain ⟨x, a, hx⟩ := carrierCoordinate_denominator M p i
  have hflag : x ∈ carrierCoordinateFlag M p (i.val + 1) := by
    intro j hj
    have hij : i ≠ j := by
      intro he
      subst j
      omega
    rw [hx j]
    simp only [Finsupp.single_apply, if_neg hij, smul_zero]
  have hi : carrierCoordinate M p i x = algebraMap (𝓞 K) K (a : 𝓞 K) := by
    rw [hx i]
    simp only [Finsupp.single_eq_same, Algebra.smul_def, mul_one]
  have hmem : carrierCoordinate M p i x ∈
      carrierFlagIdeal M p i := ⟨⟨x, hflag⟩, rfl⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2 (hi.symm.trans hmem)

/-- The exact coordinate image is an invertible fractional ideal. -/
theorem carrierFlagIdeal_isUnit
    (i : Fin (p).rank) :
    IsUnit (carrierFlagIdeal M p i) := by
  letI : Module.Finite (𝓞 K) (carrierFlagIdeal M p i) := by
    change Module.Finite (𝓞 K) (LinearMap.range _)
    exact Module.Finite.range _
  exact isUnit_of_fg_ne_bot _ (Module.Finite.iff_fg.mp inferInstance)
    (carrierFlagIdeal_ne_bot M p i)


end Owner1

-- Existing owner: OriginalSupportedQuotientFlagIdealHaar.lean; carrier-only parameter substitution.
section Owner2
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


/-- A unit structure on the actual coordinate image, not another ideal class representative. -/
def carrierFlagIdealUnit
    (i : Fin (p).rank) : (Submodule (𝓞 K) K)ˣ :=
  (carrierFlagIdeal_isUnit M p i).unit

def carrierFlagFractionalIdeal
    (i : Fin (p).rank) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ActualRR.fractionalCoordinates (carrierFlagIdealUnit M p i)

theorem carrierFlagFractionalIdeal_submodule
    (i : Fin (p).rank) :
    ((carrierFlagFractionalIdeal M p i : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) = carrierFlagIdeal M p i :=
  (carrierFlagIdeal_isUnit M p i).unit_spec

/-- This Haar lattice is precisely the mixed image of the actual flag quotient ideal. -/
theorem carrierFlagIdealLattice_mem
    (i : Fin (p).rank) (z : mixedEmbedding.mixedSpace K) :
    z ∈ mixedEmbedding.idealLattice K (carrierFlagFractionalIdeal M p i) ↔
      ∃ x : K, x ∈ carrierFlagIdeal M p i ∧ mixedEmbedding K x = z := by
  rw [mixedEmbedding.mem_idealLattice]
  change (∃ x : K, x ∈
    ((carrierFlagFractionalIdeal M p i : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) ∧ mixedEmbedding K x = z) ↔ _
  rw [carrierFlagFractionalIdeal_submodule]

/-- Exact rank-one finite norm factor in the actual coordinate-flag Haar row. -/
theorem carrierFlagIdealHaar
    (i : Fin (p).rank) :
    ZLattice.covolume
        (mixedEmbedding.idealLattice K (carrierFlagFractionalIdeal M p i)) volume =
      (FractionalIdeal.absNorm
        (carrierFlagFractionalIdeal M p i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) volume := by
  let I := carrierFlagFractionalIdeal M p i
  let e : (Module.Free.ChooseBasisIndex ℤ I) ≃ (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    refine Fintype.equivOfCardEq ?_
    rw [← finrank_eq_card_chooseBasisIndex, ← finrank_eq_card_chooseBasisIndex,
      fractionalIdeal_rank]
  change ZLattice.covolume (mixedEmbedding.idealLattice K I) volume =
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (mixedEmbedding.fundamentalDomain_idealLattice K I),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (mixedEmbedding.fundamentalDomain_integerLattice K),
    ← ZSpan.fundamentalDomain_reindex (mixedEmbedding.fractionalIdealLatticeBasis K I) e,
    ZSpan.measureReal_fundamentalDomain
      ((mixedEmbedding.fractionalIdealLatticeBasis K I).reindex e) volume
      (mixedEmbedding.latticeBasis K)]
  rw [show (mixedEmbedding.fractionalIdealLatticeBasis K I).reindex e =
      (mixedEmbedding K) ∘ (basisOfFractionalIdeal K I) ∘ e.symm by
    ext1
    simp only [Basis.coe_reindex, Function.comp_apply,
      mixedEmbedding.fractionalIdealLatticeBasis_apply]]
  rw [mixedEmbedding.det_basisOfFractionalIdeal_eq_norm]


end Owner2

-- Existing owner: OriginalSupportedQuotientFlagIdealFrame.lean; carrier-only parameter substitution.
section Owner3
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


private theorem carrierFlagIdeal_span
    (i : Fin (p).rank) :
    Submodule.span K (carrierFlagIdeal M p i : Set K) = ⊤ := by
  obtain ⟨a, ha, hane⟩ :=
    (Submodule.ne_bot_iff _).mp (carrierFlagIdeal_ne_bot M p i)
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx := (Submodule.span K (carrierFlagIdeal M p i : Set K)).smul_mem
    (x / a) (Submodule.subset_span ha)
  simpa only [smul_eq_mul, div_mul_cancel₀ _ hane] using hx

/-- The scalar-extension map is the original ideal inclusion, not a chosen isomorphism. -/
def carrierFlagIdealGenericEquiv
    (i : Fin (p).rank) :
    (K ⊗[𝓞 K] carrierFlagIdeal M p i) ≃ₗ[K] K :=
  ((carrierFlagIdeal M p i).tensorEquivSpan K).trans
    ((LinearEquiv.ofEq _ _ (carrierFlagIdeal_span M p i)).trans
      Submodule.topEquiv)

theorem carrierFlagIdealGenericEquiv_tmul
    (i : Fin (p).rank)
    (k : K) (x : carrierFlagIdeal M p i) :
    carrierFlagIdealGenericEquiv M p i (k ⊗ₜ[𝓞 K] x) = k * (x : K) := rfl

def carrierFlagIdealBasis
    (i : Fin (p).rank) :
    Basis (Fin 1) K (K ⊗[𝓞 K] carrierFlagIdeal M p i) :=
  (Basis.singleton (Fin 1) K).map (carrierFlagIdealGenericEquiv M p i).symm

private theorem carrierFlagIdealBasis_det
    (i : Fin (p).rank)
    (v : Fin 1 → K ⊗[𝓞 K] carrierFlagIdeal M p i) :
    (carrierFlagIdealBasis M p i).det v =
      carrierFlagIdealGenericEquiv M p i (v 0) := by
  rw [carrierFlagIdealBasis, Basis.det_map]
  simp only [LinearEquiv.symm_symm, Basis.det_apply, Matrix.det_unique,
    Basis.toMatrix_apply, Basis.singleton_repr, Fin.default_eq_zero, Function.comp_apply]

/-- The determinant image in this normalized frame is the original ideal itself. -/
theorem carrierFlagIdeal_detIdeal
    (i : Fin (p).rank) :
    detIdeal (carrierFlagIdealBasis M p i)
      (canLattice (𝓞 K) K (carrierFlagIdeal M p i)) =
        carrierFlagIdeal M p i := by
  unfold detIdeal
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    change (carrierFlagIdealBasis M p i).det
      (fun j => (v j).val) ∈ carrierFlagIdeal M p i
    rw [carrierFlagIdealBasis_det]
    obtain ⟨x, hx⟩ := (v 0).property
    change (1 : K) ⊗ₜ[𝓞 K] x = (v 0).val at hx
    rw [← hx, carrierFlagIdealGenericEquiv_tmul, one_mul]
    exact x.property
  · intro x hx
    apply Submodule.subset_span
    refine ⟨fun _ => ⟨(1 : K) ⊗ₜ[𝓞 K] (⟨x, hx⟩ : carrierFlagIdeal M p i),
      ⟨⟨x, hx⟩, rfl⟩⟩, ?_⟩
    change (carrierFlagIdealBasis M p i).det
      (fun _ => (1 : K) ⊗ₜ[𝓞 K]
        (⟨x, hx⟩ : carrierFlagIdeal M p i)) = x
    rw [carrierFlagIdealBasis_det, carrierFlagIdealGenericEquiv_tmul, one_mul]

/-- Exact rank-one determinant data for applying the retained integral row split. -/
def carrierFlagIdealDetData
    (i : Fin (p).rank) :
    IntegralDeterminantData (𝓞 K) K (carrierFlagIdeal M p i) where
  rank := 1
  basis := carrierFlagIdealBasis M p i
  lattice := carrierFlagIdealUnit M p i
  lattice_eq := (carrierFlagIdeal_isUnit M p i).unit_spec.trans
    (carrierFlagIdeal_detIdeal M p i).symm


end Owner3

-- Existing owner: OriginalSupportedQuotientFlagDeterminant.lean; carrier-only parameter substitution.
section Owner4
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


private theorem carrierCoordinateFlag_full :
    carrierCoordinateFlag M p
      (p).rank = ⊤ := by
  apply top_unique
  intro x _ i hi
  exact False.elim (Nat.not_le_of_lt i.isLt hi)

/-- Terminal flag inclusion onto Q, with its literal underlying map. -/
def carrierFlagFullEquiv :
    carrierCoordinateFlag M p (p).rank ≃ₗ[𝓞 K]
      M :=
  (LinearEquiv.ofEq _ _ (carrierCoordinateFlag_full M p)).trans
    Submodule.topEquiv

def carrierFlagFullGenericEquiv :=
  baseChangeEquiv (K := K) (carrierFlagFullEquiv M p)

/-- Only intermediate flag frames use canBasis. The final one is exactly bQ
pulled through the original terminal inclusion. -/
def carrierFlagDetData (n : ℕ) :
    IntegralDeterminantData (𝓞 K) K (carrierCoordinateFlag M p n) := by
  by_cases hn : n = (p).rank
  · subst n
    exact IntegralDeterminantData.ofBasis (𝓞 K) K _
      ((p).basis.map
        (carrierFlagFullGenericEquiv M p).symm)
  · exact IntegralDeterminantData.ofBasis (𝓞 K) K _
      ((canBasis (𝓞 K) K (carrierCoordinateFlag M p n)).reindex
        (Fintype.equivFin _))

def carrierFlagDetScalar
    (i : Fin (p).rank) : K :=
  rowScalar (carrierFlagDetData M p i.val)
    (carrierFlagDetData M p (i.val + 1))
    (carrierFlagIdealDetData M p i)
    (carrierFlagRow M p i) (carrierFlagSection M p i)

theorem carrierFlagDetScalar_ne_zero
    (i : Fin (p).rank) :
    carrierFlagDetScalar M p i ≠ 0 :=
  rowScalar_ne_zero _ _ _ _ _

/-- Actual rowScalar_lattices application, with the same normalized ideal
coordinate whose plain Haar covolume has already been evaluated. -/
theorem carrierFlagDetData_step
    (i : Fin (p).rank) :
    ((carrierFlagDetData M p (i.val + 1)).lattice : Submodule (𝓞 K) K) =
      Submodule.span (𝓞 K) {carrierFlagDetScalar M p i} *
        (((carrierFlagDetData M p i.val).lattice : Submodule (𝓞 K) K) *
          carrierFlagIdeal M p i) := by
  have h := rowScalar_lattices (carrierFlagDetData M p i.val)
    (carrierFlagDetData M p (i.val + 1))
    (carrierFlagIdealDetData M p i)
    (carrierFlagRow M p i) (carrierFlagSection M p i)
  simpa only [carrierFlagDetScalar, carrierFlagIdealDetData,
    carrierFlagIdealUnit, IsUnit.unit_spec] using h


end Owner4

-- Existing owner: OriginalSupportedQuotientFlagMixedRow.lean; carrier-only parameter substitution.
section Owner5
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


abbrev carrierFlagMixedSpace (n : ℕ) :=
  Fin (carrierFlagDetData M p n).rank → mixedEmbedding.mixedSpace K

def carrierFlagMixed (n : ℕ) : carrierCoordinateFlag M p n →ₗ[ℤ]
    carrierFlagMixedSpace M p n :=
  LinearMap.pi fun j => (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
    ((((Finsupp.lapply j).comp (carrierFlagDetData M p n).basis.repr.toLinearMap).restrictScalars ℤ).comp ((TensorProduct.mk (𝓞 K) K
        (carrierCoordinateFlag M p n) 1).restrictScalars ℤ))

def carrierFlagMixedLattice (n : ℕ) :
    Submodule ℤ (carrierFlagMixedSpace M p n) :=
  LinearMap.range (carrierFlagMixed M p n)

variable (i : Fin (p).rank)

def carrierFlagIdealMixed : carrierFlagIdeal M p i →ₗ[ℤ]
    (Fin 1 → mixedEmbedding.mixedSpace K) :=
  LinearMap.pi fun _ => (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
    ((carrierFlagIdeal M p i).subtype.restrictScalars ℤ)

private theorem carrierFlagIdeal_repr
    (x : carrierFlagIdeal M p i) (j : Fin 1) :
    (carrierFlagIdealDetData M p i).basis.repr ((1 : K) ⊗ₜ[𝓞 K] x) j =
      (x : K) := by
  change (Basis.singleton (Fin 1) K).repr
    (carrierFlagIdealGenericEquiv M p i ((1 : K) ⊗ₜ[𝓞 K] x)) j = _
  rw [Basis.singleton_repr, carrierFlagIdealGenericEquiv_tmul, one_mul]

def carrierFlagIntegralSplit :=
  (carrierFlagRow M p i).split (carrierFlagSection M p i)

def carrierFlagGenericSplit :=
  genericRowSplit (K := K) (carrierFlagIntegralSplit M p i)

private theorem carrierFlagRowRank :
    (carrierFlagDetData M p i.val).rank + 1 =
      (carrierFlagDetData M p (i.val + 1)).rank :=
  rowRankEquality _ _ (carrierFlagIdealDetData M p i)
    (carrierFlagRow M p i) (carrierFlagSection M p i)

def carrierFlagProductBasis :=
  (finProdBasis (carrierFlagDetData M p i.val).basis
    (carrierFlagIdealDetData M p i).basis).reindex
      (finCongr (carrierFlagRowRank M p i))

def carrierFlagMatrix :=
  LinearMap.toMatrix (carrierFlagProductBasis M p i)
    (carrierFlagDetData M p (i.val + 1)).basis
    (carrierFlagGenericSplit M p i).toLinearMap

def carrierFlagMixedConcat :
    (carrierFlagMixedSpace M p i.val × (Fin 1 → mixedEmbedding.mixedSpace K)) →ₗ[ℝ]
      carrierFlagMixedSpace M p (i.val + 1) where
  toFun x j := Sum.elim x.1 x.2
    (finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j))
  map_add' x y := by
    funext j
    change Sum.elim (fun k => x.1 k + y.1 k) (fun k => x.2 k + y.2 k)
        (finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j)) =
      Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j)) +
      Sum.elim y.1 y.2
        (finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j))
    cases finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j) <;> rfl
  map_smul' r x := by
    funext j
    change Sum.elim (fun k => r • x.1 k) (fun k => r • x.2 k)
        (finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j)) =
      r • Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j))
    cases finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j) <;> rfl

def carrierFlagMixedCoordinateMap :=
  (Matrix.toLin' ((carrierFlagMatrix M p i).map (mixedEmbedding K))).restrictScalars ℝ

def carrierFlagMixedSplit :=
  (carrierFlagMixedCoordinateMap M p i).comp
    (carrierFlagMixedConcat M p i)

private theorem carrierFlagMixedConcat_integral
    (a : carrierCoordinateFlag M p i.val)
    (b : carrierFlagIdeal M p i) :
    carrierFlagMixedConcat M p i
        (carrierFlagMixed M p i.val a, carrierFlagIdealMixed M p i b) =
      fun j => mixedEmbedding K ((carrierFlagProductBasis M p i).repr
        ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b) j) := by
  funext j
  simp only [carrierFlagProductBasis, finProdBasis, Basis.repr_reindex_apply]
  change Sum.elim _ _
    (finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j)) = _
  cases finSumFinEquiv.symm ((finCongr (carrierFlagRowRank M p i)).symm j) with
  | inl k => rfl
  | inr k =>
    change mixedEmbedding K (b : K) = mixedEmbedding K
      ((carrierFlagIdealDetData M p i).basis.repr ((1 : K) ⊗ₜ[𝓞 K] b) k)
    rw [carrierFlagIdeal_repr]

theorem carrierFlagMixedSplit_integral
    (a : carrierCoordinateFlag M p i.val)
    (b : carrierFlagIdeal M p i) :
    carrierFlagMixedSplit M p i
        (carrierFlagMixed M p i.val a, carrierFlagIdealMixed M p i b) =
      carrierFlagMixed M p (i.val + 1)
        (carrierFlagIntegralSplit M p i (a,b)) := by
  change (carrierFlagMixedCoordinateMap M p i)
    (carrierFlagMixedConcat M p i
      (carrierFlagMixed M p i.val a, carrierFlagIdealMixed M p i b)) = _
  rw [carrierFlagMixedConcat_integral]
  funext j
  change (((carrierFlagMatrix M p i).map (mixedEmbedding K)) *ᵥ
    (fun k => mixedEmbedding K ((carrierFlagProductBasis M p i).repr
      ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b) k))) j = _
  calc
    _ = mixedEmbedding K (((carrierFlagMatrix M p i) *ᵥ
        (fun k => (carrierFlagProductBasis M p i).repr
          ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b) k)) j) := by
      simpa only [Function.comp_def] using
        (RingHom.map_mulVec (mixedEmbedding K) (carrierFlagMatrix M p i)
          (fun k => (carrierFlagProductBasis M p i).repr
            ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b) k) j).symm
    _ = mixedEmbedding K ((carrierFlagDetData M p (i.val + 1)).basis.repr
        (carrierFlagGenericSplit M p i
          ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b)) j) := by
      exact congrArg (fun v : Fin (carrierFlagDetData M p (i.val + 1)).rank → K =>
        mixedEmbedding K (v j))
        (LinearMap.toMatrix_mulVec_repr (carrierFlagProductBasis M p i)
          (carrierFlagDetData M p (i.val + 1)).basis
          (carrierFlagGenericSplit M p i).toLinearMap
          ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b))
    _ = mixedEmbedding K ((carrierFlagDetData M p (i.val + 1)).basis.repr
        ((1 : K) ⊗ₜ[𝓞 K] carrierFlagIntegralSplit M p i (a,b)) j) := by
      exact congrArg (fun z => mixedEmbedding K
        ((carrierFlagDetData M p (i.val + 1)).basis.repr z j))
        (genericRowSplit_tmul (K := K) (carrierFlagIntegralSplit M p i) (1 : K) a b)
    _ = _ := rfl

/-- Both directions use the retained actual integral split, not a volume hypothesis. -/
theorem carrierFlag_mixed_lattice_image :
    Set.range (carrierFlagMixed M p (i.val + 1)) =
      carrierFlagMixedSplit M p i ''
        (Set.range (carrierFlagMixed M p i.val) ×ˢ
          Set.range (carrierFlagIdealMixed M p i)) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    let ab := (carrierFlagIntegralSplit M p i).symm q
    refine ⟨(carrierFlagMixed M p i.val ab.1,
      carrierFlagIdealMixed M p i ab.2),
      ⟨⟨ab.1, rfl⟩, ⟨ab.2, rfl⟩⟩, ?_⟩
    rw [carrierFlagMixedSplit_integral]
    exact congrArg (carrierFlagMixed M p (i.val + 1))
      ((carrierFlagIntegralSplit M p i).apply_symm_apply q)
  · rintro ⟨⟨u,v⟩, ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩, rfl⟩
    exact ⟨carrierFlagIntegralSplit M p i (a,b),
      (carrierFlagMixedSplit_integral M p i a b).symm⟩


end Owner5

-- Existing owner: OriginalSupportedQuotientFlagJacobian.lean; carrier-only parameter substitution.
section Owner6
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)

variable
  (i : Fin (p).rank)

theorem carrierFlagMatrix_det :
    (carrierFlagMatrix M p i).det = carrierFlagDetScalar M p i := by
  change (LinearMap.toMatrix (carrierFlagProductBasis M p i)
    (carrierFlagDetData M p (i.val + 1)).basis
    (carrierFlagGenericSplit M p i).toLinearMap).det =
      determinantScalar (carrierFlagProductBasis M p i)
        (carrierFlagDetData M p (i.val + 1)).basis
        (carrierFlagGenericSplit M p i)
  unfold determinantScalar
  rw [Basis.det_apply]
  apply congrArg Matrix.det
  ext j k
  exact LinearMap.toMatrix_apply _ _ _ j k

/-- This is the actual row scalar, not a scalar supplied to a covolume theorem. -/
theorem carrierFlag_matrix_jacobian :
    |LinearMap.det (carrierFlagMixedCoordinateMap M p i)| =
      ∏ w : InfinitePlace K, (w (carrierFlagDetScalar M p i)) ^ w.mult := by
  let A := carrierFlagMatrix M p i
  let r := (carrierFlagDetData M p (i.val + 1)).rank
  let bQ := Pi.basis fun _ : Fin r => integralBasis K
  let bR := Pi.basis fun _ : Fin r => mixedEmbedding.latticeBasis K
  have hm : LinearMap.toMatrix bR bR (carrierFlagMixedCoordinateMap M p i) =
      (LinearMap.toMatrix bQ bQ ((Matrix.toLin' A).restrictScalars ℚ)).map
        (algebraMap ℚ ℝ) := by
    ext ⟨j, k⟩ ⟨l, m⟩
    simp only [LinearMap.toMatrix_apply', bR, bQ, Pi.basis_repr,
      Pi.basis_apply, carrierFlagMixedCoordinateMap, LinearMap.restrictScalars_apply,
      Matrix.toLin'_apply, Matrix.map_apply]
    have hr : ((A.map (mixedEmbedding K)) *ᵥ
        Pi.single l (mixedEmbedding.latticeBasis K m)) j =
        mixedEmbedding K (A j l * integralBasis K m) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply,
        mixedEmbedding.latticeBasis_apply, mul_ite, map_mul]
    have hq : (A *ᵥ Pi.single l (integralBasis K m)) j =
        A j l * integralBasis K m := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    change (mixedEmbedding.latticeBasis K).repr
      (((A.map (mixedEmbedding K)) *ᵥ Pi.single l (mixedEmbedding.latticeBasis K m)) j) k =
      (algebraMap ℚ ℝ) ((integralBasis K).repr
        ((A *ᵥ Pi.single l (integralBasis K m)) j) k)
    rw [hr, hq, mixedEmbedding.latticeBasis_repr_apply]
    rfl
  rw [← LinearMap.det_toMatrix bR, hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    LinearMap.det_toMatrix, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  change |((Algebra.norm ℚ A.det : ℚ) : ℝ)| = _
  rw [← Rat.cast_abs, ← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
  simp only [mixedEmbedding.normAtPlace_apply, A, carrierFlagMatrix_det]


end Owner6

-- Existing owner: OriginalSupportedQuotientFlagHaarStep.lean; carrier-only parameter substitution.
section Owner7
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)

variable
  (i : Fin (p).rank)

private abbrev flagLeftSpace := carrierFlagMixedSpace M p i.val
private abbrev flagNextSpace := carrierFlagMixedSpace M p (i.val + 1)
private abbrev flagIdealSpace := Fin 1 → mixedEmbedding.mixedSpace K
private abbrev flagLeft := carrierFlagMixedLattice M p i.val
private abbrev flagNext := carrierFlagMixedLattice M p (i.val + 1)
def carrierFlagIdealMixedLattice :=
  LinearMap.range (carrierFlagIdealMixed M p i)
private abbrev flagIdeal := carrierFlagIdealMixedLattice M p i

private theorem flagConcat_function :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (carrierFlagDetData M p (i.val + 1)).rank =>
      mixedEmbedding.mixedSpace K)
      (finSumFinEquiv.trans (finCongr (carrierFlagRowRank M p i)))) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (carrierFlagDetData M p i.val).rank ⊕ Fin 1 =>
        mixedEmbedding.mixedSpace K)).symm =
      ⇑(carrierFlagMixedConcat M p i) := by
  let e := finSumFinEquiv.trans (finCongr (carrierFlagRowRank M p i))
  funext x j
  obtain ⟨k, rfl⟩ := e.surjective j
  rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  change Sum.rec x.1 x.2 k = Sum.elim x.1 x.2 (e.symm (e k))
  rw [e.symm_apply_apply]
  cases k <;> rfl

private theorem flagConcat_volumePreserving :
    MeasurePreserving (carrierFlagMixedConcat M p i) := by
  let e := finSumFinEquiv.trans (finCongr (carrierFlagRowRank M p i))
  let X := fun _ : Fin (carrierFlagDetData M p (i.val + 1)).rank => mixedEmbedding.mixedSpace K
  have h := (volume_measurePreserving_piCongrLeft X e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun j => X (e j)))
  rw [flagConcat_function M p i] at h
  exact h

private theorem flagConcat_bijective :
    Function.Bijective (carrierFlagMixedConcat M p i) := by
  let e := finSumFinEquiv.trans (finCongr (carrierFlagRowRank M p i))
  let X := fun _ : Fin (carrierFlagDetData M p (i.val + 1)).rank => mixedEmbedding.mixedSpace K
  have h := (MeasurableEquiv.piCongrLeft X e).bijective.comp
    (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm.bijective
  rw [flagConcat_function M p i] at h
  exact h

private theorem flagRealDet_ne_zero :
    LinearMap.det (carrierFlagMixedCoordinateMap M p i) ≠ 0 := by
  have hp : 0 < ∏ w : InfinitePlace K,
      (w (carrierFlagDetScalar M p i)) ^ w.mult := by
    apply Finset.prod_pos
    intro w _
    exact pow_pos (InfinitePlace.pos_iff.mpr (carrierFlagDetScalar_ne_zero M p i)) _
  rw [← carrierFlag_matrix_jacobian M p i] at hp
  exact abs_pos.mp hp

private def flagMatrixEquiv : flagNextSpace M p i ≃L[ℝ] flagNextSpace M p i :=
  ((carrierFlagMixedCoordinateMap M p i).equivOfDetNeZero
    (flagRealDet_ne_zero M p i)).toContinuousLinearEquiv

private def flagConcatEquiv :
    (flagLeftSpace M p i × flagIdealSpace (K := K)) ≃L[ℝ] flagNextSpace M p i :=
  (LinearEquiv.ofBijective (carrierFlagMixedConcat M p i)
    (flagConcat_bijective M p i)).toContinuousLinearEquiv
private def flagSplitEquiv := (flagConcatEquiv M p i).trans (flagMatrixEquiv M p i)

private instance flagSpace_Haar (n : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (carrierFlagMixedSpace M p n)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin (carrierFlagDetData M p n).rank) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance flagIdealSpace_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (flagIdealSpace (K := K))) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin 1) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance flagSpace_Borel (n : ℕ) :
    BorelSpace (carrierFlagMixedSpace M p n) := by
  exact @Pi.borelSpace (Fin (carrierFlagDetData M p n).rank)
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance flagIdealSpace_Borel : BorelSpace (flagIdealSpace (K := K)) := by
  exact @Pi.borelSpace (Fin 1) (fun _ => mixedEmbedding.mixedSpace K) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance flagProd_Borel : BorelSpace (flagLeftSpace M p i × flagIdealSpace (K := K)) :=
  Prod.borelSpace
private instance flagProd_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (flagLeftSpace M p i × flagIdealSpace (K := K))) :=
  Measure.prod.instIsAddHaarMeasure volume volume

private theorem flag_comap :
    ZLattice.comap ℝ (flagNext M p i) (flagSplitEquiv M p i).toLinearMap =
      (flagLeft M p i).prod (flagIdeal M p i) := by
  ext x
  change carrierFlagMixedSplit M p i x ∈
    Set.range (carrierFlagMixed M p (i.val + 1)) ↔ _
  rw [carrierFlag_mixed_lattice_image M p i]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have he : y = x := (flagSplitEquiv M p i).injective hxy
    simpa only [he] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

section DescendingStep
variable [DiscreteTopology (flagNext M p i)]
  [IsZLattice ℝ (flagNext M p i)]

private instance flagProd_discrete :
    DiscreteTopology ((flagLeft M p i).prod (flagIdeal M p i)) := by
  rw [← flag_comap M p i]
  infer_instance
private instance flagProd_isZLattice :
    IsZLattice ℝ ((flagLeft M p i).prod (flagIdeal M p i)) := by
  constructor
  have hs := IsZLattice.span_top (K := ℝ)
    (L := ZLattice.comap ℝ (flagNext M p i) (flagSplitEquiv M p i).toLinearMap)
  rwa [flag_comap M p i] at hs

private instance flagLeft_discrete : DiscreteTopology (flagLeft M p i) := by
  let f : flagLeft M p i → (flagLeft M p i).prod (flagIdeal M p i) :=
    fun x => ⟨(x.val, 0), ⟨x.2, (flagIdeal M p i).zero_mem⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.1) h)
private instance flagIdeal_discrete : DiscreteTopology (flagIdeal M p i) := by
  let f : flagIdeal M p i → (flagLeft M p i).prod (flagIdeal M p i) :=
    fun x => ⟨(0, x.val), ⟨(flagLeft M p i).zero_mem, x.2⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.2) h)
private instance flagLeft_isZLattice :
    IsZLattice ℝ (E := flagLeftSpace M p i) (flagLeft M p i) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.fst ℝ
      (flagLeftSpace M p i) (flagIdealSpace (K := K))))
      (IsZLattice.span_top (K := ℝ) (L := (flagLeft M p i).prod (flagIdeal M p i)))
    have hi : (LinearMap.fst ℝ (flagLeftSpace M p i) (flagIdealSpace (K := K))) ''
        (SetLike.coe ((flagLeft M p i).prod (flagIdeal M p i))) =
        (SetLike.coe (flagLeft M p i)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact ha
      · intro hx; exact ⟨(x,0), ⟨hx, (flagIdeal M p i).zero_mem⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.fst ℝ (flagLeftSpace M p i) (flagIdealSpace (K := K))) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.fst_surjective
        (R := ℝ) (M := flagLeftSpace M p i) (M₂ := flagIdealSpace (K := K)))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h

private instance flagIdeal_isZLattice :
    IsZLattice ℝ (E := flagIdealSpace (K := K)) (flagIdeal M p i) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.snd ℝ
      (flagLeftSpace M p i) (flagIdealSpace (K := K))))
      (IsZLattice.span_top (K := ℝ) (L := (flagLeft M p i).prod (flagIdeal M p i)))
    have hi : (LinearMap.snd ℝ (flagLeftSpace M p i) (flagIdealSpace (K := K))) ''
        (SetLike.coe ((flagLeft M p i).prod (flagIdeal M p i))) =
        (SetLike.coe (flagIdeal M p i)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact hb
      · intro hx; exact ⟨(0,x), ⟨(flagLeft M p i).zero_mem, hx⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.snd ℝ (flagLeftSpace M p i) (flagIdealSpace (K := K))) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.snd_surjective
        (R := ℝ) (M := flagLeftSpace M p i) (M₂ := flagIdealSpace (K := K)))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h


/-- The downward induction step supplies both actual lattice properties. -/
theorem carrierFlag_previous_lattice :
    DiscreteTopology (carrierFlagMixedLattice M p i.val) ∧
      IsZLattice ℝ (carrierFlagMixedLattice M p i.val) :=
  ⟨inferInstance, inferInstance⟩

private theorem flagSplit_measurePreserving :
    MeasurePreserving (flagSplitEquiv M p i)
      (ENNReal.ofReal |LinearMap.det (carrierFlagMixedCoordinateMap M p i)| • volume) volume := by
  let f := carrierFlagMixedCoordinateMap M p i
  have hf : LinearMap.det f ≠ 0 := flagRealDet_ne_zero M p i
  have hm : MeasurePreserving (flagMatrixEquiv M p i)
      (ENNReal.ofReal |LinearMap.det f| • volume) volume := by
    refine ⟨(flagMatrixEquiv M p i).continuous.measurable, ?_⟩
    change Measure.map f (ENNReal.ofReal |LinearMap.det f| • volume) = volume
    rw [Measure.map_smul, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
      smul_smul, abs_inv, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr hf), ENNReal.ofReal_one, one_smul]
  have hc : MeasurePreserving (flagConcatEquiv M p i) := flagConcat_volumePreserving M p i
  have hc' : MeasurePreserving (flagConcatEquiv M p i)
      (ENNReal.ofReal |LinearMap.det f| • volume)
      (ENNReal.ofReal |LinearMap.det f| • volume) := by
    refine ⟨hc.measurable, ?_⟩
    rw [Measure.map_smul, hc.map_eq]
  exact hm.comp hc'

/-- Exact actual flag Haar step, with only lattice induction hypotheses. -/
theorem carrierFlagHaar_step :
    ZLattice.covolume (carrierFlagMixedLattice M p (i.val + 1)) volume =
      (∏ w : InfinitePlace K, (w (carrierFlagDetScalar M p i)) ^ w.mult) *
        ZLattice.covolume (carrierFlagMixedLattice M p i.val) volume *
        ZLattice.covolume (carrierFlagIdealMixedLattice M p i) volume := by
  let f := carrierFlagMixedCoordinateMap M p i
  letI : Measure.IsAddHaarMeasure
      (ENNReal.ofReal |LinearMap.det f| •
        (volume : Measure (flagLeftSpace M p i × flagIdealSpace (K := K)))) :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (flagRealDet_ne_zero M p i)))
      ENNReal.ofReal_ne_top
  have hc := ZLattice.covolume_comap (flagNext M p i) volume
    (ENNReal.ofReal |LinearMap.det f| • volume) (flagSplit_measurePreserving M p i)
  rw [flag_comap M p i] at hc
  rw [ActualRR.actualHaarCovolume_smul _ _ _ (abs_pos.mpr (flagRealDet_ne_zero M p i))] at hc
  have hp : ZLattice.covolume ((flagLeft M p i).prod (flagIdeal M p i)) volume =
      ZLattice.covolume (flagLeft M p i) volume *
        ZLattice.covolume (flagIdeal M p i) volume := by
    change ZLattice.covolume ((flagLeft M p i).prod (flagIdeal M p i))
      ((volume : Measure (flagLeftSpace M p i)).prod (volume : Measure (flagIdealSpace (K := K)))) = _
    exact (boundaryFlagProduct%) (flagLeft M p i) (flagIdeal M p i) volume volume
  rw [hp, carrierFlag_matrix_jacobian M p i] at hc
  exact hc.symm.trans (mul_assoc _ _ _).symm

end DescendingStep

end Owner7

-- Existing owner: OriginalSupportedQuotientFlagEndpoint.lean; carrier-only parameter substitution.
section Owner8
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


private def flagFullBasisData :
    IntegralDeterminantData (𝓞 K) K
      (carrierCoordinateFlag M p (p).rank) := by
  exact IntegralDeterminantData.ofBasis (𝓞 K) K _
    ((p).basis.map
      (carrierFlagFullGenericEquiv M p).symm)

private theorem flagFullData_eq :
    carrierFlagDetData M p (p).rank =
      flagFullBasisData M p := by
  have hr : (p).rank =
      (p).rank := rfl
  unfold carrierFlagDetData
  rw [dif_pos hr]
  rfl

/-- In particular, no independent full-flag basis changes its rank or frame. -/
theorem carrierFlagFull_rank :
    (carrierFlagDetData M p (p).rank).rank =
      (p).rank := by
  rw [flagFullData_eq M p]
  rfl

theorem carrierFlag_rank (n : ℕ) (hn : n ≤ (p).rank) :
    (carrierFlagDetData M p n).rank = n := by
  induction hn using Nat.decreasingInduction with
  | self => exact carrierFlagFull_rank M p
  | @of_succ k hk ih =>
    have hr := carrierFlagRowRank M p ⟨k, hk⟩
    change (carrierFlagDetData M p k).rank + 1 =
      (carrierFlagDetData M p (k + 1)).rank at hr
    omega

/-- The forced equality-of-index coordinate transport, not a changed volume form. -/
def carrierFlagFullMixedEquiv :
    carrierFlagMixedSpace M p (p).rank ≃L[ℝ]
      carrierMixedSpace M p :=
  (LinearEquiv.piCongrLeft ℝ
    (fun _ : Fin (p).rank => mixedEmbedding.mixedSpace K)
      (finCongr (carrierFlagFull_rank M p))).toContinuousLinearEquiv

theorem carrierFlagFullMixed_integral
    (x : carrierCoordinateFlag M p (p).rank) :
    carrierFlagFullMixedEquiv M p
      (carrierFlagMixed M p (p).rank x) =
        fun j => mixedEmbedding K ((p).basis.repr
          ((1 : K) ⊗ₜ[𝓞 K] (carrierFlagFullEquiv M p x)) j) := by
  funext j
  change mixedEmbedding K
    ((carrierFlagDetData M p (p).rank).basis.repr
      ((1 : K) ⊗ₜ[𝓞 K] x) ((finCongr (carrierFlagFull_rank M p)).symm j)) = _
  have hrepr : ∀ (D : IntegralDeterminantData (𝓞 K) K
      (carrierCoordinateFlag M p (p).rank))
      (hd : D = flagFullBasisData M p)
      (hr : D.rank = (p).rank),
      D.basis.repr ((1 : K) ⊗ₜ[𝓞 K] x) ((finCongr hr).symm j) =
        (p).basis.repr
          (carrierFlagFullGenericEquiv M p ((1 : K) ⊗ₜ[𝓞 K] x)) j := by
    intro D hd hr
    subst D
    rfl
  rw [hrepr _ (flagFullData_eq M p) (carrierFlagFull_rank M p)]
  congr 2

theorem carrierFlagFullMixed_volumePreserving :
    MeasurePreserving (carrierFlagFullMixedEquiv M p) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : Fin (p).rank => mixedEmbedding.mixedSpace K)
    (finCongr (carrierFlagFull_rank M p))

/-- Both lattice images use the literal full-flag inclusion and its inverse. -/
theorem carrierFlagFull_lattice_comap :
    ZLattice.comap ℝ (carrierMixedLattice M p)
      (carrierFlagFullMixedEquiv M p).toLinearMap =
      carrierFlagMixedLattice M p (p).rank := by
  ext z
  change carrierFlagFullMixedEquiv M p z ∈
    carrierMixedLattice M p ↔ _
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(carrierFlagFullEquiv M p).symm x, ?_⟩
    apply (carrierFlagFullMixedEquiv M p).injective
    rw [carrierFlagFullMixed_integral, LinearEquiv.apply_symm_apply]
    exact hx
  · rintro ⟨x, rfl⟩
    refine ⟨carrierFlagFullEquiv M p x, ?_⟩
    exact (carrierFlagFullMixed_integral M p x).symm

/-- Terminal determinant image is exactly the retained Q determinant image. -/
theorem carrierFlagFull_detIdeal :
    (carrierFlagDetData M p (p).rank).lattice =
      (p).lattice := by
  apply Units.ext
  rw [flagFullData_eq M p, (flagFullBasisData M p).lattice_eq]
  change detIdeal ((p).basis.map
      (carrierFlagFullGenericEquiv M p).symm)
    (canLattice (𝓞 K) K _) = ((p).lattice : Submodule (𝓞 K) K)
  rw [(p).lattice_eq]
  have ht := canLattice_map_baseChangeEquiv (K := K)
    (carrierFlagFullEquiv M p).symm
  change (canLattice (𝓞 K) K _).map
    ((carrierFlagFullGenericEquiv M p).symm.toLinearMap.restrictScalars (𝓞 K)) =
      canLattice (𝓞 K) K _ at ht
  rw [← ht]
  exact detIdeal_map_basis _ _ _


end Owner8

-- Existing owner: OriginalSupportedQuotientFlagNormStep.lean; carrier-only parameter substitution.
section Owner9
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


def carrierFlagFractionalDet (n : ℕ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ActualRR.fractionalCoordinates (carrierFlagDetData M p n).lattice

theorem carrierFlagFractionalDet_step
    (i : Fin (p).rank) :
    (carrierFlagFractionalDet M p (i.val + 1) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (carrierFlagDetScalar M p i) *
        ((carrierFlagFractionalDet M p i.val : FractionalIdeal (𝓞 K)⁰ K) *
          (carrierFlagFractionalIdeal M p i : FractionalIdeal (𝓞 K)⁰ K)) := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [carrierFlagFractionalDet, FractionalIdeal.coe_mul,
    FractionalIdeal.coe_spanSingleton, ActualRR.fractionalCoordinates_submodule,
    carrierFlagFractionalIdeal_submodule]
  exact carrierFlagDetData_step M p i

/-- Same weighted absolute scalar as the actual mixed-row Jacobian. -/
theorem carrierFlagNorm_step
    (i : Fin (p).rank) :
    (FractionalIdeal.absNorm
      (carrierFlagFractionalDet M p (i.val + 1) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (∏ w : InfinitePlace K, (w (carrierFlagDetScalar M p i)) ^ w.mult) *
        (FractionalIdeal.absNorm
          (carrierFlagFractionalDet M p i.val : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (FractionalIdeal.absNorm
          (carrierFlagFractionalIdeal M p i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have hp : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
      (carrierFlagDetScalar M p i)) : ℝ) =
      ∏ w : InfinitePlace K, (w (carrierFlagDetScalar M p i)) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton,
      ← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply]
  rw [carrierFlagFractionalDet_step, map_mul, map_mul, Rat.cast_mul, Rat.cast_mul, hp]
  ring


end Owner9

-- Existing owner: OriginalSupportedQuotientHaarDeterminant.lean; carrier-only parameter substitution.
section Owner10
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)


private instance quotientOriginal_discrete :
    DiscreteTopology (carrierMixedLattice M p) :=
  carrierMixedLattice_isDiscrete M p
private instance quotientOriginal_lattice :
    IsZLattice ℝ (carrierMixedLattice M p) :=
  carrierMixedLattice_isZLattice M p
private instance quotientOriginal_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (carrierMixedSpace M p)) :=
  carrierMixed_Haar M p
private instance quotientOriginal_Borel : BorelSpace (carrierMixedSpace M p) := by
  exact @Pi.borelSpace (Fin (p.rank))
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance quotientFlagSpace_Haar (n : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (carrierFlagMixedSpace M p n)) :=
  flagSpace_Haar M p n
private instance quotientFlagSpace_Borel (n : ℕ) :
    BorelSpace (carrierFlagMixedSpace M p n) :=
  flagSpace_Borel M p n
private instance quotientIdealSpace_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (Fin 1 → mixedEmbedding.mixedSpace K)) :=
  flagIdealSpace_Haar
private instance quotientIdealSpace_Borel : BorelSpace (Fin 1 → mixedEmbedding.mixedSpace K) :=
  flagIdealSpace_Borel

/-- Descending from the actual Q lattice discharges every local Haar-step hypothesis. -/
theorem carrierFlag_lattice (n : ℕ)
    (hn : n ≤ (p).rank) :
    ∃ hd : DiscreteTopology (carrierFlagMixedLattice M p n),
      letI := hd
      IsZLattice ℝ (carrierFlagMixedLattice M p n) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    have hd : DiscreteTopology (carrierFlagMixedLattice M p
        (p).rank) := by
      rw [← carrierFlagFull_lattice_comap M p]
      infer_instance
    refine ⟨hd, ?_⟩
    constructor
    have hs := IsZLattice.span_top (K := ℝ)
      (L := ZLattice.comap ℝ (carrierMixedLattice M p)
        (carrierFlagFullMixedEquiv M p).toLinearMap)
    rwa [carrierFlagFull_lattice_comap M p] at hs
  | @of_succ k hk ih =>
    obtain ⟨hd, hs⟩ := ih
    letI := hd
    letI := hs
    exact ⟨(carrierFlag_previous_lattice M p ⟨k, hk⟩).1,
      (carrierFlag_previous_lattice M p ⟨k, hk⟩).2⟩

private theorem quotientIdeal_mixed_comap
    (i : Fin (p).rank) :
    ZLattice.comap ℝ
      (mixedEmbedding.idealLattice K (carrierFlagFractionalIdeal M p i))
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ (mixedEmbedding.mixedSpace K)).toLinearMap =
        carrierFlagIdealMixedLattice M p i := by
  ext z
  change z 0 ∈ mixedEmbedding.idealLattice K (carrierFlagFractionalIdeal M p i) ↔ _
  rw [carrierFlagIdealLattice_mem M p i]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact he
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩

private theorem quotientIdeal_mixed_volume
    (i : Fin (p).rank) :
    ZLattice.covolume (carrierFlagIdealMixedLattice M p i) volume =
      (FractionalIdeal.absNorm
        (carrierFlagFractionalIdeal M p i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) volume := by
  have hp : MeasurePreserving
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ (mixedEmbedding.mixedSpace K)) :=
    volume_preserving_piUnique (fun _ : Fin 1 => mixedEmbedding.mixedSpace K)
  have hc := ZLattice.covolume_comap
    (mixedEmbedding.idealLattice K (carrierFlagFractionalIdeal M p i))
    volume volume hp
  rw [quotientIdeal_mixed_comap M p i] at hc
  exact hc.trans (carrierFlagIdealHaar M p i)

private theorem quotientFlag_zero_Haar :
    ZLattice.covolume (carrierFlagMixedLattice M p 0) volume = 1 := by
  obtain ⟨hd, hs⟩ := carrierFlag_lattice M p 0 (Nat.zero_le _)
  letI := hd
  letI := hs
  letI : IsEmpty (Fin (carrierFlagDetData M p 0).rank) := by
    rw [carrierFlag_rank M p 0 (Nat.zero_le _)]
    infer_instance
  have hf : IsAddFundamentalDomain (carrierFlagMixedLattice M p 0)
      Set.univ (volume : Measure (carrierFlagMixedSpace M p 0)) := by
    apply IsAddFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet
    intro x
    exact ⟨0, Set.mem_univ _, fun y _ => Subsingleton.elim _ _⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume hf]
  change ((volume : Measure (Fin (carrierFlagDetData M p 0).rank →
    mixedEmbedding.mixedSpace K)) Set.univ).toReal = 1
  change ((Measure.pi (fun _ : Fin (carrierFlagDetData M p 0).rank =>
    (volume : Measure (mixedEmbedding.mixedSpace K)))) Set.univ).toReal = 1
  rw [Measure.pi_empty_univ, ENNReal.toReal_one]

private theorem quotientFlag_zero_Det :
    (carrierFlagDetData M p 0).lattice = 1 := by
  letI : IsEmpty (Fin (carrierFlagDetData M p 0).rank) := by
    rw [carrierFlag_rank M p 0 (Nat.zero_le _)]
    infer_instance
  apply Units.ext
  rw [(carrierFlagDetData M p 0).lattice_eq]
  simp only [detIdeal, Basis.det_apply, Matrix.det_isEmpty, Set.range_const,
    Units.val_one]
  exact Submodule.one_eq_span.symm

/-- Literal induction of the actual Haar and determinant-image recurrences. -/
theorem carrierFlagHaar_det (n : ℕ)
    (hn : n ≤ (p).rank) :
    ZLattice.covolume (carrierFlagMixedLattice M p n) volume =
      (FractionalIdeal.absNorm
        (carrierFlagFractionalDet M p n : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^ n := by
  induction n with
  | zero =>
    rw [quotientFlag_zero_Haar M p]
    simp only [carrierFlagFractionalDet, quotientFlag_zero_Det M p,
      ActualRR.fractionalCoordinates, map_one, Units.val_one, FractionalIdeal.absNorm_one,
      Rat.cast_one, pow_zero, mul_one]
  | succ n ih =>
    let i : Fin (p).rank := ⟨n, hn⟩
    obtain ⟨hd, hs⟩ := carrierFlag_lattice M p (n + 1) hn
    letI := hd
    letI := hs
    have hv := carrierFlagHaar_step M p i
    have hi := quotientIdeal_mixed_volume M p i
    have hnorm := carrierFlagNorm_step M p i
    change ZLattice.covolume (carrierFlagMixedLattice M p (n + 1)) volume = _ at hv
    rw [hv, hi, ih (Nat.le_of_succ_le hn), hnorm, pow_succ]
    ring

/-- The actual finite bridge required by the original arithmetic χ readback.
There are no finite/projective, lattice-image, volume or scalar premises. -/
theorem carrierHaar_det :
    ZLattice.covolume (carrierMixedLattice M p) volume =
      (FractionalIdeal.absNorm
        (ActualRR.fractionalCoordinates (p).lattice :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^
          (p).rank := by
  have hc := ZLattice.covolume_comap (carrierMixedLattice M p)
    volume volume (carrierFlagFullMixed_volumePreserving M p)
  rw [carrierFlagFull_lattice_comap M p] at hc
  rw [← hc, carrierFlagHaar_det M p _ (le_refl _)]
  simp only [carrierFlagFractionalDet, carrierFlagFull_detIdeal M p]


end Owner10


section ExactIndexReadback
variable {K : Type} [Field K] [NumberField K]

def latticeNorm (I : (Submodule (𝓞 K) K)ˣ) : ℝ :=
  FractionalIdeal.absNorm
    (ActualRR.fractionalCoordinates I : FractionalIdeal (𝓞 K)⁰ K)

@[simp] theorem latticeNorm_one : latticeNorm (K := K) 1 = 1 := by
  simp [latticeNorm, ActualRR.fractionalCoordinates]

@[simp] theorem latticeNorm_mul (I J : (Submodule (𝓞 K) K)ˣ) :
    latticeNorm (I * J) = latticeNorm I * latticeNorm J := by
  simp [latticeNorm, ActualRR.fractionalCoordinates, map_mul]

theorem latticeNorm_ne_zero (I : (Submodule (𝓞 K) K)ˣ) : latticeNorm I ≠ 0 := by
  have h := (ActualRR.fractionalCoordinates I).isUnit.map FractionalIdeal.absNorm
  exact Rat.cast_ne_zero.mpr h.ne_zero

@[simp] theorem latticeNorm_inv (I : (Submodule (𝓞 K) K)ˣ) :
    latticeNorm I⁻¹ = (latticeNorm I)⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ (latticeNorm_ne_zero I)).mp
  rw [← latticeNorm_mul, inv_mul_cancel, latticeNorm_one]

variable (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
  (p : IntegralDeterminantData (𝓞 K) K M)

/-- Same injectivity proof as OriginalInsertionFirstBoundaryVolume,
with only its finite-projective carrier and retained basis exposed. -/
theorem carrierMixedMap_injective : Function.Injective (carrierMixedMap M p) := by
  letI : Module.IsTorsionFree (𝓞 K) M :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot).mpr Module.Flat.torsion_eq_bot
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hg : (1 : K) ⊗ₜ[𝓞 K] x = 0 := by
    apply p.basis.repr.injective
    rw [map_zero]
    ext i
    change p.basis.repr ((1 : K) ⊗ₜ[𝓞 K] x) i = 0
    apply mixedEmbedding_injective K
    change carrierMixedMap M p x = 0 at hx
    calc
      _ = (carrierMixedMap M p x) i := rfl
      _ = 0 := congrFun hx i
      _ = mixedEmbedding K 0 := (mixedEmbedding K).map_zero.symm
  have ht : x ∈ Submodule.torsion (𝓞 K) M := by
    have heq : (TensorProduct.mk (𝓞 K) K M 1) x =
        (TensorProduct.mk (𝓞 K) K M 1) 0 :=
      hg.trans (TensorProduct.tmul_zero (R := 𝓞 K) M (1 : K)).symm
    obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_iff_exists (𝓞 K)⁰
      (TensorProduct.mk (𝓞 K) K M 1) (x₁ := x) (x₂ := 0)).mp heq
    exact (Submodule.mem_torsion_iff x).mpr ⟨r, hr.trans (smul_zero r)⟩
  have hz : Submodule.torsion (𝓞 K) M = ⊥ :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot).mp inferInstance
  rwa [hz] at ht

theorem ofBasis_lattice_eq :
    (IntegralDeterminantData.ofBasis (𝓞 K) K M p.basis).lattice = p.lattice := by
  apply Units.ext
  exact (IntegralDeterminantData.ofBasis (𝓞 K) K M p.basis).lattice_eq.trans
    p.lattice_eq.symm

variable {M}
variable {N : Type} [AddCommGroup N] [Module (𝓞 K) N]
  [Module.Finite (𝓞 K) N] [Module.Projective (𝓞 K) N]
  {n : ℕ} (bM : Basis (Fin n) K (K ⊗[𝓞 K] M))
  (bN : Basis (Fin n) K (K ⊗[𝓞 K] N))
  (f : M →ₗ[𝓞 K] N)

/-- Literal image-index readback, using the retained all-rank lattice-index
proof. The only compatibility input is equality of actual coordinate maps;
no volume, norm, index or cardinality identity is supplied. -/
theorem actualMap_card_coker_eq_norm_ratio
    (hcoord : ∀ x : M,
      bN.repr ((1 : K) ⊗ₜ[𝓞 K] f x) = bM.repr ((1 : K) ⊗ₜ[𝓞 K] x)) :
    (Nat.card (N ⧸ LinearMap.range f) : ℝ) =
      latticeNorm (IntegralDeterminantData.ofBasis (𝓞 K) K M bM).lattice /
        latticeNorm (IntegralDeterminantData.ofBasis (𝓞 K) K N bN).lattice := by
  let pM := IntegralDeterminantData.ofBasis (𝓞 K) K M bM
  let pN := IntegralDeterminantData.ofBasis (𝓞 K) K N bN
  let u := carrierMixedMap M pM
  let v := carrierMixedMap N pN
  let LM := carrierMixedLattice M pM
  let LN := carrierMixedLattice N pN
  let L : Submodule ℤ N := (LinearMap.range f).restrictScalars ℤ
  have hv : Function.Injective v := carrierMixedMap_injective N pN
  have hmaps (x : M) : v (f x) = u x := by
    funext i
    exact congrArg (fun z : Fin n →₀ K => mixedEmbedding K (z i)) (hcoord x)
  have hsmall : L.map v = LM := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hmaps x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨f x, ⟨x, rfl⟩, hmaps x⟩
  have hlarge : (⊤ : Submodule ℤ N).map v = LN := by
    rw [Submodule.map_top]
    rfl
  have hle : LM ≤ LN := by
    rintro z ⟨x, rfl⟩
    exact ⟨f x, hmaps x⟩
  have hi : LM.toAddSubgroup.relIndex LN.toAddSubgroup =
      Nat.card (N ⧸ LinearMap.range f) := by
    rw [← hsmall, ← hlarge, Submodule.map_toAddSubgroup,
      Submodule.map_toAddSubgroup, AddSubgroup.relIndex_map_map_of_injective _ _ hv]
    change L.toAddSubgroup.relIndex ⊤ = _
    rw [AddSubgroup.relIndex_top_right]
    change Nat.card (N ⧸ L) = _
    exact Nat.card_congr
      (Submodule.Quotient.restrictScalarsEquiv ℤ (LinearMap.range f)).toEquiv
  have hc : ZLattice.covolume LM volume / ZLattice.covolume LN volume =
      (LM.toAddSubgroup.relIndex LN.toAddSubgroup : ℝ) := by
    classical
    let b₁ := Module.Free.chooseBasis ℤ LM
    let b₂ := (Module.Free.chooseBasis ℤ LN).reindex
      (((Module.Free.chooseBasis ℤ LN).ofZLatticeBasis ℝ).indexEquiv
        (b₁.ofZLatticeBasis ℝ))
    rw [AddSubgroup.relIndex_eq_natAbs_det LM.toAddSubgroup LN.toAddSubgroup hle b₁ b₂,
      Nat.cast_natAbs, Int.cast_abs]
    trans |(b₂.ofZLatticeBasis ℝ).det (b₁.ofZLatticeBasis ℝ)|
    · have hcov := ZLattice.covolume_eq_det_mul_measureReal LM volume b₁
        (b₂.ofZLatticeBasis ℝ)
      have hfund := ZLattice.covolume_eq_measure_fundamentalDomain LN volume
        (ZLattice.isAddFundamentalDomain b₂ volume)
      rw [← hfund] at hcov
      rw [hcov, mul_div_cancel_right₀ _ (ZLattice.covolume_ne_zero LN volume)]
      apply congrArg abs
      apply congrArg (b₂.ofZLatticeBasis ℝ).det
      funext i
      exact (b₁.ofZLatticeBasis_apply ℝ LM i).symm
    · rw [Basis.det_apply, Basis.det_apply, Int.cast_det]
      congr; ext i j
      rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply,
        Basis.ofZLatticeBasis_apply]
      exact b₂.ofZLatticeBasis_repr_apply ℝ LN
        ⟨(b₁ j).val, hle (b₁ j).property⟩ i
  rw [hi] at hc
  rw [← hc, carrierHaar_det M pM, carrierHaar_det N pN]
  change (latticeNorm pM.lattice *
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^ n) /
    (latticeNorm pN.lattice *
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^ n) =
        latticeNorm pM.lattice / latticeNorm pN.lattice
  have hz : ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^ n ≠ 0 :=
    pow_ne_zero _ (ZLattice.covolume_ne_zero (mixedEmbedding.integerLattice K) volume)
  field_simp [hz, latticeNorm_ne_zero pN.lattice] <;> ring

end ExactIndexReadback
end ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag
