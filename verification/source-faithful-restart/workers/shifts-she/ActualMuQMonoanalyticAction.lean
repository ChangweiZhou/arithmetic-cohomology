import ActualNativeQMonoid
import ActualTautologicalLogFrobenioid

/-!
# The full mono-analytic unit action on the ACTUAL native mu q monoid

Source: II4.9's split q monoid and III3.11.1(viii): value-group data are
held rigid while source unit portions are subjected to Ind1/2/3.
The monoid here is the IMAGE of the genuine q monoid in the actual field
unit torsion quotient. It is not an anonymous product replacement: its
product splitting is PROVED below on these actual field classes.

Every genuine automorphism of the unit perfection then acts on this actual
monoid, fixing its PARTICULAR selected q class. Source fullIsm supplies
such unit automorphisms and its every-H lattice preservation separately.
No nonlinear log-link or bounded Theta-output membership is inferred from
this action alone.
-/

noncomputable section
namespace Iut.SourceFaithful.ActualMuQMonoanalyticAction

open ActualGaloisUnits ActualNativeQMonoid

variable (p : ℕ) [Fact p.Prime]

/-- Actual norm-one unit classes embed in actual full field-function classes. -/
def unitMuEmbedding : UnitsModTorsion p →* AmbientMuQuotient p :=
  QuotientGroup.map _ _ (unitSubgroup p).subtype (CommGroup.le_comap_torsion _)

@[simp] theorem unitMuEmbedding_mk (u : UnitsBar p) :
    unitMuEmbedding p (quotientMap p u) = ambientMuMap p u.1 := rfl

theorem unitMuEmbedding_injective : Function.Injective (unitMuEmbedding p) := by
  have ht : (CommGroup.torsion (PadicAlgCl p)ˣ).comap (unitSubgroup p).subtype =
      CommGroup.torsion (UnitsBar p) := by
    ext u
    exact (unitSubgroup p).subtype_injective.isOfFinOrder_iff
  rw [← MonoidHom.ker_eq_bot_iff, unitMuEmbedding, QuotientGroup.ker_map, ht]
  exact QuotientGroup.map_mk'_self _

/-- Actual roots of unity have norm one. -/
theorem torsion_norm_one (u : (PadicAlgCl p)ˣ)
    (hu : u ∈ CommGroup.torsion (PadicAlgCl p)ˣ) : ‖(u : PadicAlgCl p)‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have h := congrArg (fun x : (PadicAlgCl p)ˣ => ‖(x : PadicAlgCl p)‖) hpow
  rw [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h

variable (q : (PadicAlgCl p)ˣ)

/-- IMAGE of the actual native q monoid in its true ambient mu quotient. -/
def muQMonoid : Submonoid (AmbientMuQuotient p) :=
  (qMonoid p q).map (ambientMuMap p)

/-- The actual q class is retained as the distinguished monoid generator. -/
def muQGenerator : muQMonoid p q :=
  ⟨ambientMuMap p q, q, ⟨1, 1, by simp⟩, rfl⟩

/-- The splitting map on actual field-function classes. -/
def muSplitMap : UnitsModTorsion p × Multiplicative ℕ →* muQMonoid p q where
  toFun a := ⟨unitMuEmbedding p a.1 * ambientMuMap p q ^ a.2.toAdd, by
    induction a.1 using QuotientGroup.induction_on with
    | H u =>
      refine ⟨u.1 * q ^ a.2.toAdd, ⟨a.2.toAdd, u, rfl⟩, ?_⟩
      rw [map_mul, map_pow]
      rfl⟩
  map_one' := by
    apply Subtype.ext
    change unitMuEmbedding p 1 * ambientMuMap p q ^ 0 = 1
    rw [map_one, pow_zero, one_mul]
  map_mul' a b := by
    apply Subtype.ext
    change unitMuEmbedding p (a.1 * b.1) * ambientMuMap p q ^ (a.2.toAdd + b.2.toAdd) =
      (unitMuEmbedding p a.1 * ambientMuMap p q ^ a.2.toAdd) *
        (unitMuEmbedding p b.1 * ambientMuMap p q ^ b.2.toAdd)
    rw [map_mul, pow_add]
    ac_rfl

/-- Passing to mu does not identify different native q exponents. -/
theorem muSplitMap_injective (hq : ‖(q : PadicAlgCl p)‖ < 1) :
    Function.Injective (muSplitMap p q) := by
  rintro ⟨u, n⟩ ⟨v, m⟩ h
  induction u using QuotientGroup.induction_on with
  | H u =>
    induction v using QuotientGroup.induction_on with
    | H v =>
      have he := congrArg Subtype.val h
      change unitMuEmbedding p (quotientMap p u) * ambientMuMap p q ^ n.toAdd =
        unitMuEmbedding p (quotientMap p v) * ambientMuMap p q ^ m.toAdd at he
      have hraw : ambientMuMap p (u.1 * q ^ n.toAdd) =
          ambientMuMap p (v.1 * q ^ m.toAdd) := by
        simpa only [map_mul, map_pow, unitMuEmbedding_mk] using he
      have ht := torsion_norm_one p _ (QuotientGroup.eq_iff_div_mem.mp hraw)
      change ‖(((u.1 * q ^ n.toAdd) / (v.1 * q ^ m.toAdd) : (PadicAlgCl p)ˣ) :
        PadicAlgCl p)‖ = 1 at ht
      rw [Units.val_div_eq_div_val, norm_div, decomposition_norm p q n.toAdd u,
        decomposition_norm p q m.toAdd v] at ht
      have hpowers : ‖(q : PadicAlgCl p)‖ ^ n.toAdd = ‖(q : PadicAlgCl p)‖ ^ m.toAdd :=
        (div_eq_one_iff_eq (pow_pos (q_norm_pos p q) m.toAdd).ne').mp ht
      have hnm : n = m := congrArg Multiplicative.ofAdd
        ((pow_right_strictAnti₀ (q_norm_pos p q) hq).injective hpowers)
      subst m
      apply Prod.ext
      · apply unitMuEmbedding_injective p
        exact mul_right_cancel he
      · rfl

/-- Every actual mu q class has a genuine prequotient unit representative. -/
theorem muSplitMap_surjective : Function.Surjective (muSplitMap p q) := by
  rintro ⟨y, x, ⟨n, u, rfl⟩, rfl⟩
  refine ⟨(quotientMap p u, Multiplicative.ofAdd n), ?_⟩
  apply Subtype.ext
  change unitMuEmbedding p (quotientMap p u) * ambientMuMap p q ^ n =
    ambientMuMap p (u.1 * q ^ n)
  rw [unitMuEmbedding_mk, map_mul, map_pow]

/-- PROVED actual field-class splitting, retaining the distinguished root. -/
def muSplitEquiv (hq : ‖(q : PadicAlgCl p)‖ < 1) :
    UnitsModTorsion p × Multiplicative ℕ ≃* muQMonoid p q :=
  MulEquiv.ofBijective (muSplitMap p q)
    ⟨muSplitMap_injective p q hq, muSplitMap_surjective p q⟩

@[simp] theorem muSplit_generator :
    muSplitMap p q (1, Multiplicative.ofAdd 1) = muQGenerator p q := by
  apply Subtype.ext
  change unitMuEmbedding p 1 * ambientMuMap p q ^ 1 = ambientMuMap p q
  rw [map_one, pow_one, one_mul]

/-- The full actual unit-perfection automorphism acts, while the source's
rigid value-group factor is fixed. No ring-automorphism restriction. -/
def monoanalyticQEquiv (hq : ‖(q : PadicAlgCl p)‖ < 1)
    (e : UnitsModTorsion p ≃* UnitsModTorsion p) : muQMonoid p q ≃* muQMonoid p q :=
  (muSplitEquiv p q hq).symm.trans
    ((MulEquiv.prodCongr e (MulEquiv.refl (Multiplicative ℕ))).trans (muSplitEquiv p q hq))

/-- Its literal action in the PROVED actual splitting coordinates. -/
theorem monoanalyticQEquiv_split (hq : ‖(q : PadicAlgCl p)‖ < 1)
    (e : UnitsModTorsion p ≃* UnitsModTorsion p) (u : UnitsModTorsion p) (n : ℕ) :
    monoanalyticQEquiv p q hq e (muSplitMap p q (u, Multiplicative.ofAdd n)) =
      muSplitMap p q (e u, Multiplicative.ofAdd n) := by
  exact congrArg (fun a => muSplitEquiv p q hq
    (MulEquiv.prodCongr e (MulEquiv.refl (Multiplicative ℕ)) a))
      ((muSplitEquiv p q hq).symm_apply_apply (u, Multiplicative.ofAdd n))

/-- The PARTICULAR original q marking is fixed, not merely some generator. -/
theorem monoanalyticQEquiv_generator (hq : ‖(q : PadicAlgCl p)‖ < 1)
    (e : UnitsModTorsion p ≃* UnitsModTorsion p) :
    monoanalyticQEquiv p q hq e (muQGenerator p q) = muQGenerator p q := by
  rw [← muSplit_generator, monoanalyticQEquiv_split, map_one]

/-- Stage condition uses the IMAGE of actual prequotient H-fixed units. -/
def stageMuQMonoid (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (H : Subgroup (GK p K)) (hq : ‖(q : PadicAlgCl p)‖ < 1)
    (_hfix : ∀ σ ∈ H, σ (q : PadicAlgCl p) = (q : PadicAlgCl p)) :
    Submonoid (muQMonoid p q) :=
  ((invariantLattice K H).toSubmonoid.prod (⊤ : Submonoid (Multiplicative ℕ))).map
    (muSplitEquiv p q hq).toMonoidHom

/-- FullIsm's EVERY-open-H lattice condition makes the actual q-stage
image stable; it is not replaced by ambient quotient invariants. -/
theorem monoanalyticQEquiv_stage (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (H : Subgroup (GK p K)) (hq : ‖(q : PadicAlgCl p)‖ < 1)
    (hfix : ∀ σ ∈ H, σ (q : PadicAlgCl p) = (q : PadicAlgCl p))
    (e : UnitsModTorsion p ≃* UnitsModTorsion p)
    (he : ∀ x, x ∈ invariantLattice K H ↔ e x ∈ invariantLattice K H)
    {x : muQMonoid p q} (hx : x ∈ stageMuQMonoid p q K H hq hfix) :
    monoanalyticQEquiv p q hq e x ∈ stageMuQMonoid p q K H hq hfix := by
  obtain ⟨⟨u, n⟩, hu, rfl⟩ := hx
  refine ⟨(e u, n), ⟨(he u).mp hu.1, hu.2⟩, ?_⟩
  exact (monoanalyticQEquiv_split p q hq e u n.toAdd).symm


/-- Actual fixed PREQUOTIENT field q functions at H. -/
def fixedPreQMonoid (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (H : Subgroup (GK p K)) : Submonoid (qMonoid p q) where
  carrier := {x | ∀ σ ∈ H, ambientGalois p K σ x.1 = x.1}
  one_mem' σ _ := map_one _
  mul_mem' {x y} hx hy σ hσ := by
    change ambientGalois p K σ (x.1 * y.1) = x.1 * y.1
    rw [map_mul, hx σ hσ, hy σ hσ]

/-- The genuine quotient map on actual field-valued q functions. -/
def quotientQMap : qMonoid p q →* muQMonoid p q where
  toFun x := ⟨qMuMap p q x, x.1, x.2, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (qMuMap p q) x y)

/-- Image of invariants BEFORE quotienting, retained as such. -/
def fixedMuQImage (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (H : Subgroup (GK p K)) : Submonoid (muQMonoid p q) :=
  (fixedPreQMonoid p q K H).map (quotientQMap p q)

/-- On a genuine root-containing cover, the split-stage presentation is
EXACTLY the image of the actual fixed prequotient q functions. -/
theorem stage_eq_fixedMuQImage (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (H : Subgroup (GK p K)) (hq : ‖(q : PadicAlgCl p)‖ < 1)
    (hfix : ∀ σ ∈ H, σ (q : PadicAlgCl p) = (q : PadicAlgCl p)) :
    stageMuQMonoid p q K H hq hfix = fixedMuQImage p q K H := by
  have hqfix : ∀ σ ∈ H, ambientGalois p K σ q = q := by
    intro σ hσ
    apply Units.ext
    exact hfix σ hσ
  ext z
  constructor
  · rintro ⟨⟨uc, n⟩, ⟨hu, _⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hu
    refine ⟨splitMap p q (u, n), ?_, ?_⟩
    · intro σ hσ
      change ambientGalois p K σ (u.1 * q ^ n.toAdd) = u.1 * q ^ n.toAdd
      rw [map_mul, map_pow, hqfix σ hσ]
      have he : ambientGalois p K σ u.1 = u.1 := congrArg Subtype.val (hu σ hσ)
      rw [he]
    · apply Subtype.ext
      change ambientMuMap p (u.1 * q ^ n.toAdd) =
        unitMuEmbedding p (quotientMap p u) * ambientMuMap p q ^ n.toAdd
      rw [map_mul, map_pow, unitMuEmbedding_mk]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, u, hu⟩ := x.2
    have hufix : ∀ σ ∈ H, σ • u = u := by
      intro σ hσ
      apply Subtype.ext
      apply mul_right_cancel (b := q ^ n)
      calc ambientGalois p K σ u.1 * q ^ n
          = ambientGalois p K σ (u.1 * q ^ n) := by rw [map_mul, map_pow, hqfix σ hσ]
        _ = u.1 * q ^ n := by rw [← hu]; exact hx σ hσ
    refine ⟨(quotientMap p u, Multiplicative.ofAdd n), ⟨⟨u, hufix, rfl⟩, trivial⟩, ?_⟩
    apply Subtype.ext
    change unitMuEmbedding p (quotientMap p u) * ambientMuMap p q ^ n = ambientMuMap p x.1
    rw [unitMuEmbedding_mk, hu, map_mul, map_pow]

end Iut.SourceFaithful.ActualMuQMonoanalyticAction
