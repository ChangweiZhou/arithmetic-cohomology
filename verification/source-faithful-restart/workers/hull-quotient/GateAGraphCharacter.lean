import TemperedFundamentalGroups.Andre.TateObject
import Iut.EtaleTheta.TemperedCovering
import Iut.Anabelian.TemperedAndre
import Iut.Anabelian.AdicCompletion
import ActualOriginalThetaQEvaluationIntegral
import LocalSourceBindingNativeScheme

/-!
# The graph character `C` on the ORIGINAL `Π_X` (Gate A, premise `C`)

Recovered source module (the old export omitted it; it is imported by `GateADoubleOriginal`).
It is rebuilt from the dependent modules and the original library APIs only; no field of the
consumer is assumed.

**Generic part** (any field `k` of characteristic `0`, the Galois presentation
`Genuine.orbifold E ℓ M false` of a model orbicurve):

* `xR`, `yR`, `coord_equation`: the generic point `(x, y)` as elements of the coordinate ring
  `R` (the integral closure of `k[x]` in `L_X`), satisfying the equation of `E`;
* `vcX`, `vcY`, `vc_equation`: a change of variables `C = (u, r, s, t)` sends a solution of `E`
  in any `k`-algebra to a solution of `C • E` (`x' = u⁻²(x − r)`, `y' = u⁻³(y − s(x − r) − t)`);
* `TateForm`: a change of variables bringing `E` into the Tate normal form
  `y² + xy = x³ + π² b₄ x + π² b₆` over the valuation ring `O`;
* `origData`: the resulting `TemperedFundamentalGroups.TateObject.Data` on the ORIGINAL ring;
* `presCharacter`: the deck character `TateObject.character` of the Tate `ℤ`-cover `X₀`
  (EtTh §1) on any presentation EQUAL to the original Galois presentation;
* `presCharacter_exists_ne_one`: it is nontrivial (Theorem B of tempered-fundamental-groups,
  `Iut.EtaleTheta.TateObject.exists_character_ne_one'`).

**Original part** (`GateATateModel`): the Tate structure of the original local data, the original
presentation equality `nativeAffine_eq`, and the Tate form `originalTateForm` with `π = z^ℓ = √q`
(so `b₆ = a₆(q)/q` is a unit).

**The graph character** `graphCharacter`: the deck character of `X₀` has image `nℤ` with `n ≠ 0`
(the value `n = 1` is not available from the library). It is normalized by the canonical
isomorphism `nℤ ≅ ℤ` (`Iut.EtaleTheta.subgroupEquivInt`), which does not change the kernel:
`graphCharacter_ker` identifies `Π_Y = ker C` with the kernel of the deck character of `X₀`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v

open Iut.Anabelian Iut.Anabelian.Genuine AffOrbicurve TemperedFundamentalGroups Pi1.Orbifold
open WeierstrassCurve Polynomial

namespace Iut.SourceFaithful.GateAGraphCharacter

/-! ### Changes of variables on solutions in a `k`-algebra -/

section VariableChange
variable {k : Type u} [Field k] (E : WeierstrassCurve k) (C : VariableChange k)
  {S : Type v} [CommRing S] [Algebra k S]

/-- `x' = u⁻²(x − r)`. -/
def vcX (x : S) : S := algebraMap k S ((C.u⁻¹ : kˣ) : k) ^ 2 * (x - algebraMap k S C.r)

/-- `y' = u⁻³(y − s(x − r) − t)`. -/
def vcY (x y : S) : S :=
  algebraMap k S ((C.u⁻¹ : kˣ) : k) ^ 3 *
    (y - algebraMap k S C.s * (x - algebraMap k S C.r) - algebraMap k S C.t)

/-- **A change of variables sends a solution of `E` to a solution of `C • E`.** -/
theorem vc_equation (x y : S)
    (h : y ^ 2 + algebraMap k S E.a₁ * x * y + algebraMap k S E.a₃ * y =
      x ^ 3 + algebraMap k S E.a₂ * x ^ 2 + algebraMap k S E.a₄ * x + algebraMap k S E.a₆) :
    vcY C x y ^ 2 + algebraMap k S (C • E).a₁ * vcX C x * vcY C x y +
        algebraMap k S (C • E).a₃ * vcY C x y =
      vcX C x ^ 3 + algebraMap k S (C • E).a₂ * vcX C x ^ 2 +
        algebraMap k S (C • E).a₄ * vcX C x + algebraMap k S (C • E).a₆ := by
  simp only [vcX, vcY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, map_mul, map_add, map_sub, map_pow, map_ofNat]
  linear_combination (algebraMap k S ((C.u⁻¹ : kˣ) : k)) ^ 6 * h

end VariableChange

/-! ### The generic point in the coordinate ring -/

section Generic
variable {k : Type u} [Field k] (E : WeierstrassCurve k)

/-- The generic `x` as an element of the coordinate ring of a subfield `L ∋ x`. -/
def xR (L : IntermediateField (K₀ k (xG E)) (Ω E)) (hx : xG E ∈ L) : CoordRing k (xG E) L :=
  CoordRing.mk (xG E) hx (by
    have : xG E = algebraMap (A₀ k (xG E)) (Ω E)
        ⟨xG E, Algebra.self_mem_adjoin_singleton k (xG E)⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap)

/-- `y` is integral over `k[x]`. -/
theorem isIntegral_yG_A₀ [E.IsElliptic] : IsIntegral (A₀ k (xG E)) (yG E) := by
  have h := (Affine.equation_iff _ _).mp (nonsingular_generic E).1
  let xx : A₀ k (xG E) := ⟨xG E, Algebra.self_mem_adjoin_singleton k (xG E)⟩
  let b : A₀ k (xG E) := algebraMap k (A₀ k (xG E)) E.a₁ * xx + algebraMap k (A₀ k (xG E)) E.a₃
  let c : A₀ k (xG E) := xx ^ 3 + algebraMap k (A₀ k (xG E)) E.a₂ * xx ^ 2 +
    algebraMap k (A₀ k (xG E)) E.a₄ * xx + algebraMap k (A₀ k (xG E)) E.a₆
  refine ⟨X ^ 2 + (C b * X - C c), monic_X_pow_add ?_, ?_⟩
  · refine (degree_sub_le _ _).trans_lt ?_
    refine max_lt ((degree_C_mul_X_le _).trans_lt (by norm_num)) ?_
    exact degree_C_le.trans_lt (by norm_num)
  · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, b, c, xx]
    change yG E ^ 2 + ((algebraMap k (Ω E) E.a₁ * xG E + algebraMap k (Ω E) E.a₃) *
      yG E - (xG E ^ 3 + algebraMap k (Ω E) E.a₂ * xG E ^ 2 +
      algebraMap k (Ω E) E.a₄ * xG E + algebraMap k (Ω E) E.a₆)) = 0
    have h' : yG E ^ 2 + algebraMap k (Ω E) E.a₁ * xG E * yG E + algebraMap k (Ω E) E.a₃ * yG E =
        xG E ^ 3 + algebraMap k (Ω E) E.a₂ * xG E ^ 2 + algebraMap k (Ω E) E.a₄ * xG E +
          algebraMap k (Ω E) E.a₆ := h
    linear_combination h'

/-- The generic `y` as an element of the coordinate ring of a subfield `L ∋ y`. -/
def yR [E.IsElliptic] (L : IntermediateField (K₀ k (xG E)) (Ω E)) (hy : yG E ∈ L) :
    CoordRing k (xG E) L :=
  CoordRing.mk (yG E) hy (isIntegral_yG_A₀ E)

theorem val_algebraMap (L : IntermediateField (K₀ k (xG E)) (Ω E)) (c : k) :
    algebraMap (CoordRing k (xG E) L) (Ω E) (algebraMap k (CoordRing k (xG E) L) c) =
      algebraMap k (Ω E) c := rfl

/-- **The generic point satisfies the equation of `E` in the coordinate ring.** -/
theorem coord_equation [E.IsElliptic] (L : IntermediateField (K₀ k (xG E)) (Ω E))
    (hx : xG E ∈ L) (hy : yG E ∈ L) :
    yR E L hy ^ 2 + algebraMap k (CoordRing k (xG E) L) E.a₁ * xR E L hx * yR E L hy +
        algebraMap k (CoordRing k (xG E) L) E.a₃ * yR E L hy =
      xR E L hx ^ 3 + algebraMap k (CoordRing k (xG E) L) E.a₂ * xR E L hx ^ 2 +
        algebraMap k (CoordRing k (xG E) L) E.a₄ * xR E L hx +
          algebraMap k (CoordRing k (xG E) L) E.a₆ := by
  apply CoordRing.algebraMap_injective
  simp only [map_add, map_mul, map_pow, val_algebraMap]
  exact (Affine.equation_iff _ _).mp (nonsingular_generic E).1

/-- The transformed generic `x` is transcendental over `k`. -/
theorem transcendental_vcX [CharZero k] [E.IsElliptic] (C : VariableChange k)
    (L : IntermediateField (K₀ k (xG E)) (Ω E)) (hx : xG E ∈ L) :
    Transcendental k (vcX C (xR E L hx)) := by
  intro halg
  let φ : CoordRing k (xG E) L →ₐ[k] Ω E :=
    { algebraMap (CoordRing k (xG E) L) (Ω E) with commutes' := fun _ => rfl }
  have h1 : IsIntegral k (φ (vcX C (xR E L hx))) := halg.isIntegral.map φ
  have himg : φ (vcX C (xR E L hx)) =
      algebraMap k (Ω E) ((C.u⁻¹ : kˣ) : k) ^ 2 * (xG E - algebraMap k (Ω E) C.r) := by
    simp only [vcX, map_mul, map_pow, map_sub, AlgHom.commutes]
    rfl
  have hu : algebraMap k (Ω E) (C.u : k) * algebraMap k (Ω E) ((C.u⁻¹ : kˣ) : k) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hxG : xG E = algebraMap k (Ω E) (C.u : k) ^ 2 * φ (vcX C (xR E L hx)) +
      algebraMap k (Ω E) C.r := by
    rw [himg]
    linear_combination (-(xG E) + algebraMap k (Ω E) C.r) *
      (algebraMap k (Ω E) (C.u : k) * algebraMap k (Ω E) ((C.u⁻¹ : kˣ) : k) + 1) * hu
  have : IsIntegral k (xG E) := by
    rw [hxG]
    exact ((isIntegral_algebraMap.pow 2).mul h1).add isIntegral_algebraMap
  exact transcendental_xG E this.isAlgebraic

end Generic

/-! ### Tate forms and the Tate data on the original ring -/

/-- **A Tate form of `E` over `O`**: a change of variables `C` with
`C • E : y² + xy = x³ + π² b₄ x + π² b₆`, `π ∈ O` a nonzero non-unit and `b₄, b₆ ∈ O`. -/
structure TateForm {k : Type u} [Field k] (O : ValuationSubring k) (E : WeierstrassCurve k) where
  /-- The change of variables. -/
  C : VariableChange k
  /-- The parameter `π`. -/
  π : O
  /-- `a₄ = π² b₄`. -/
  b₄ : O
  /-- `a₆ = π² b₆`. -/
  b₆ : O
  π_ne_zero : π ≠ 0
  π_mem : π ∈ IsLocalRing.maximalIdeal O
  a₁ : (C • E).a₁ = 1
  a₂ : (C • E).a₂ = 0
  a₃ : (C • E).a₃ = 0
  a₄ : (C • E).a₄ = (π : k) ^ 2 * b₄
  a₆ : (C • E).a₆ = (π : k) ^ 2 * b₆

section Orbifold
attribute [local instance low] Classical.propDecidable
variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]
  (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point)

/-- The acting group of the ORIGINAL (`pm = false`) Galois presentation is trivial. -/
theorem pmFalse_subsingleton : Subsingleton (Genuine.orbifold E ℓ M false).A := by
  change Subsingleton (((Genuine.galoisData E ℓ M false).H) ⧸
    (Genuine.galoisData E ℓ M false).H.subgroupOf (Genuine.galoisData E ℓ M false).H)
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      apply QuotientGroup.eq.mpr
      exact (a⁻¹ * b).property

/-- **The Tate data on the ORIGINAL coordinate ring** given by a Tate form: the transformed
generic point `(x', y')` solves `y² + xy = x³ + π² b₄ x + π² b₆`. -/
def origData (O : ValuationSubring k) (C : VariableChange k) (π b₄ b₆ : O) (hπ : π ≠ 0)
    (hπm : π ∈ IsLocalRing.maximalIdeal O) (h₁ : (C • E).a₁ = 1) (h₂ : (C • E).a₂ = 0)
    (h₃ : (C • E).a₃ = 0) (h₄ : (C • E).a₄ = (π : k) ^ 2 * b₄)
    (h₆ : (C • E).a₆ = (π : k) ^ 2 * b₆) :
    TateObject.Data O (Genuine.orbifold E ℓ M false).R where
  π := π
  b₄ := b₄
  b₆ := b₆
  π_ne_zero := hπ
  π_mem := hπm
  x := vcX C (xR E (galoisData E ℓ M false).L (xG_yG_mem_geomField E ℓ M).1)
  y := vcY C (xR E (galoisData E ℓ M false).L (xG_yG_mem_geomField E ℓ M).1)
    (yR E (galoisData E ℓ M false).L (xG_yG_mem_geomField E ℓ M).2)
  equation := by
    have h := vc_equation E C _ _ (coord_equation E (galoisData E ℓ M false).L
      (xG_yG_mem_geomField E ℓ M).1 (xG_yG_mem_geomField E ℓ M).2)
    rw [h₁, h₂, h₃, h₄, h₆] at h
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at h
    exact h

variable (T : TateForm (canonicalValuationSubring k) E)

/-- **The deck character of the Tate `ℤ`-cover `X₀`** on any presentation EQUAL to the ORIGINAL
Galois presentation. -/
def presCharacter (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    Y.canonicalTemperedPi1 →* Multiplicative ℤ := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact TateObject.character (A := (Genuine.orbifold E ℓ M false).A)
    (origData E ℓ M _ T.C T.π T.b₄ T.b₆ T.π_ne_zero T.π_mem T.a₁ T.a₂ T.a₃ T.a₄ T.a₆) _ _

theorem presCharacter_continuous (Y : AffineOrbifold k)
    (hY : Y = Genuine.orbifold E ℓ M false) : Continuous (presCharacter E ℓ M T Y hY) := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact TateObject.continuous_character _ _ _

/-- **The deck character of `X₀` is nontrivial** (Theorem B of tempered-fundamental-groups), when
the canonical valuation ring of `k` is a complete DVR of mixed characteristic with perfect residue
field and the Tate form has unit `b₆`. -/
theorem presCharacter_exists_ne_one
    [IsDiscreteValuationRing (canonicalValuationSubring k)]
    [IsAdicComplete (IsLocalRing.maximalIdeal (canonicalValuationSubring k))
      (canonicalValuationSubring k)]
    [PerfectField (IsLocalRing.ResidueField (canonicalValuationSubring k))]
    (hp : ∃ p : ℕ, p.Prime ∧
      (p : canonicalValuationSubring k) ∈ IsLocalRing.maximalIdeal (canonicalValuationSubring k))
    (hb : IsUnit T.b₆) (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    ∃ α, presCharacter E ℓ M T Y hY α ≠ 1 := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  haveI : Algebra.Smooth k (Genuine.orbifold E ℓ M false).R :=
    Pi1.Orbifold.GaloisData.smooth_R (Genuine.galoisData E ℓ M false)
  haveI : IsAlgClosed (Genuine.orbifold E ℓ M false).Ω :=
    inferInstanceAs (IsAlgClosed (Genuine.Ω E))
  obtain ⟨p, hp, hpm⟩ := hp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (canonicalValuationSubring k)
  have h2 : (2 : canonicalValuationSubring k) ≠ 0 := fun h =>
    two_ne_zero (congrArg Subtype.val h : ((2 : canonicalValuationSubring k) : k) = 0)
  have hΔ : TateNormal.tateDisc T.π T.b₄ T.b₆ ≠ 0 := by
    intro h
    have hW := TateNormal.Δ_eq_tateDisc (π := T.π) (b₄ := T.b₄) (b₆ := T.b₆)
      (canonicalValuationSubring k).subtype (T.C • E) T.a₁ T.a₂ T.a₃
      (by rw [T.a₄]; simp) (by rw [T.a₆]; simp)
    rw [h, map_zero] at hW
    exact (T.C • E).isUnit_Δ.ne_zero hW
  exact Iut.EtaleTheta.TateObject.exists_character_ne_one'
    (origData E ℓ M _ T.C T.π T.b₄ T.b₆ T.π_ne_zero T.π_mem T.a₁ T.a₂ T.a₃ T.a₄ T.a₆) _ _
    p hp hpm (Pi1.Orbifold.GaloisData.ringKrullDim_R (Genuine.galoisData E ℓ M false)) ϖ hϖ
    (TateNormal.squarefree_dpoly T.π T.b₄ T.b₆ h2 hΔ) (Or.inl hb)
    (transcendental_vcX E T.C _ _)

end Orbifold

/-! ### Normalizing a nontrivial character to `ℤ` -/

section Normalize
variable {G : Type*} [Group G] (χ : G →* Multiplicative ℤ) (h : ∃ g, χ g ≠ 1)

include h in
theorem range_ne_bot : χ.range ≠ ⊥ := by
  obtain ⟨g, hg⟩ := h
  intro hb
  exact hg ((Subgroup.mem_bot).1 (hb ▸ MonoidHom.mem_range.2 ⟨g, rfl⟩))

/-- The character `χ` normalized by the canonical isomorphism `range χ = nℤ ≅ ℤ`. -/
def normalized : G →* Multiplicative ℤ :=
  (Iut.EtaleTheta.subgroupEquivInt χ.range (range_ne_bot χ h)).toMonoidHom.comp χ.rangeRestrict

theorem normalized_surjective : Function.Surjective (normalized χ h) :=
  (Iut.EtaleTheta.subgroupEquivInt χ.range (range_ne_bot χ h)).surjective.comp
    χ.rangeRestrict_surjective

theorem normalized_ker : (normalized χ h).ker = χ.ker := by
  rw [normalized, MonoidHom.ker_comp_of_injective _ _
    (Iut.EtaleTheta.subgroupEquivInt χ.range (range_ne_bot χ h)).injective,
    MonoidHom.ker_rangeRestrict]

theorem normalized_continuous [TopologicalSpace G] (hχ : Continuous χ) : Continuous (normalized χ h) := by
  have h1 : Continuous χ.rangeRestrict := hχ.subtype_mk _
  exact (continuous_of_discreteTopology
    (f := ⇑(Iut.EtaleTheta.subgroupEquivInt χ.range (range_ne_bot χ h)).toMonoidHom)).comp h1

end Normalize

end Iut.SourceFaithful.GateAGraphCharacter

/-! ### The ORIGINAL Tate model -/

namespace Iut.SourceFaithful.GateATateModel

open NumberField TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints GateAGraphCharacter
attribute [local instance low] Classical.propDecidable

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
variable (hb : Iut.IsBadK D (D.V.sectFin w))
variable (z : rootFiber D htwo (D.V.sectFin w))

/-- The ORIGINAL Tate parameter `q` (of the local Θ-data Tate structure on the literal curve). -/
abbrev tateParam : TateParameter (K h27 D w) := (localTate h27 D w hw).t

/-- The ORIGINAL change of variables to the Tate curve. -/
abbrev modelChange : VariableChange (K h27 D w) := (localTate h27 D w hw).C

theorem modelChange_smul :
    modelChange h27 D w hw • (localCurve h27 D w).E = (tateParam h27 D w hw).tateCurve :=
  (localTate h27 D w hw).hC

include hb in
/-- `‖2‖ = 1` at the original bad place. -/
theorem norm_two : ‖(2 : K h27 D w)‖ = 1 :=
  ActualOriginalThetaQEvaluationIntegral.norm_two h27 D w hb

theorem twelve_ne_zero' : (12 : K h27 D w) ≠ 0 := by norm_num

include hb in
/-- The ORIGINAL Tate parameter is `z^{2ℓ}` for every original root choice `z`. -/
theorem tateParameter_eq_root_pow : ((tateParam h27 D w hw).q : K h27 D w) =
    ((z.val : (K h27 D w)ˣ) : K h27 D w) ^ (2 * D.ℓ) := by
  rw [← Units.val_pow_eq_pow_val, original_root_power h27 D htwo w hw hb z]

/-- The ORIGINAL local curve has `pm = false` (`LocalSourceBindingNativeScheme`). -/
theorem original_pm_false : (localCurve h27 D w).pm = false :=
  LocalSourceBindingNativeScheme.original_pm_false h27 D w

/-- **The ORIGINAL presentation is the Galois presentation with `pm = false`.** -/
theorem nativeAffine_eq : nativeAffine h27 D w =
    Genuine.orbifold (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
      false :=
  (congrArg Sigma.fst (Orbicurve.temperedPresentation_of_charZero (localCurve h27 D w))).trans
    (congrArg (Genuine.orbifold (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M) (original_pm_false h27 D w))

/-- The canonical valuation ring of the original completion is its unit ball (as in
`Iut.mem_canonicalValuationSubring_iff`). -/
theorem mem_O_iff (x : K h27 D w) :
    x ∈ canonicalValuationSubring (K h27 D w) ↔ ‖x‖ ≤ 1 := by
  rw [Iut.Anabelian.AdicCompletion.canonicalValuationSubring_eq, norm_le_one_iff_valued]
  exact Iff.rfl

/-- A unit of the canonical valuation ring has norm `1`. -/
theorem norm_unit_eq_one (a : (canonicalValuationSubring (K h27 D w))ˣ) :
    ‖((a : canonicalValuationSubring (K h27 D w)) : K h27 D w)‖ = 1 := by
  have h1 : ‖((a : canonicalValuationSubring (K h27 D w)) : K h27 D w)‖ ≤ 1 :=
    (mem_O_iff h27 D w _).1 (a : canonicalValuationSubring (K h27 D w)).2
  have h2 : ‖(((a⁻¹ : (canonicalValuationSubring (K h27 D w))ˣ) :
      canonicalValuationSubring (K h27 D w)) : K h27 D w)‖ ≤ 1 :=
    (mem_O_iff h27 D w _).1 ((a⁻¹ : (canonicalValuationSubring (K h27 D w))ˣ) :
      canonicalValuationSubring (K h27 D w)).2
  have hmul : ‖((a : canonicalValuationSubring (K h27 D w)) : K h27 D w)‖ *
      ‖(((a⁻¹ : (canonicalValuationSubring (K h27 D w))ˣ) :
        canonicalValuationSubring (K h27 D w)) : K h27 D w)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact norm_one
  nlinarith [norm_nonneg ((a : canonicalValuationSubring (K h27 D w)) : K h27 D w),
    norm_nonneg (((a⁻¹ : (canonicalValuationSubring (K h27 D w))ˣ) :
      canonicalValuationSubring (K h27 D w)) : K h27 D w)]

/-- `√q = z^ℓ`. -/
abbrev sqrtQ : K h27 D w := ((z.val ^ D.ℓ : (K h27 D w)ˣ) : K h27 D w)

include hb in
theorem sqrtQ_sq : sqrtQ h27 D htwo w z ^ 2 = ((tateParam h27 D w hw).q : K h27 D w) := by
  rw [tateParameter_eq_root_pow h27 D htwo w hw hb z]
  simp only [sqrtQ, Units.val_pow_eq_pow_val]
  ring

include hw hb in
theorem norm_sqrtQ_lt_one : ‖sqrtQ h27 D htwo w z‖ < 1 := by
  have h1 := (tateParam h27 D w hw).norm_lt_one
  rw [← sqrtQ_sq h27 D htwo w hw hb z, norm_pow] at h1
  by_contra h
  have : 1 ≤ ‖sqrtQ h27 D htwo w z‖ ^ 2 := one_le_pow₀ (not_lt.1 h)
  linarith

theorem sqrtQ_ne_zero : sqrtQ h27 D htwo w z ≠ 0 := Units.ne_zero _

theorem norm_q_pos : 0 < ‖((tateParam h27 D w hw).q : K h27 D w)‖ :=
  norm_pos_iff.2 (tateParam h27 D w hw).q.ne_zero

theorem norm_b₄_le : ‖(tateParam h27 D w hw).a₄ / ((tateParam h27 D w hw).q : K h27 D w)‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_q_pos h27 D w hw)]
  exact (tateParam h27 D w hw).norm_a₄_le

theorem norm_b₆_eq : ‖(tateParam h27 D w hw).a₆ / ((tateParam h27 D w hw).q : K h27 D w)‖ = 1 := by
  set t := tateParam h27 D w hw
  set q : K h27 D w := (t.q : K h27 D w)
  have hqpos : 0 < ‖q‖ := norm_q_pos h27 D w hw
  have hq1 : ‖q‖ < 1 := t.norm_lt_one
  have ha₆q : ‖t.a₆ + q‖ < ‖q‖ :=
    (t.norm_a₆_add_q_le (twelve_ne_zero' h27 D w)).trans_lt (by nlinarith)
  have ha₆ : ‖t.a₆‖ = ‖q‖ := by
    apply le_antisymm
    · calc ‖t.a₆‖ = ‖(t.a₆ + q) + (-q)‖ := by ring_nf
        _ ≤ max ‖t.a₆ + q‖ ‖-q‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = ‖q‖ := by rw [norm_neg]; exact max_eq_right ha₆q.le
    · have : ‖q‖ ≤ max ‖t.a₆ + q‖ ‖-t.a₆‖ := by
        calc ‖q‖ = ‖(t.a₆ + q) + (-t.a₆)‖ := by ring_nf
          _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
      rw [norm_neg] at this
      rcases le_max_iff.1 this with h | h
      · exact absurd h (not_le.2 ha₆q)
      · exact h
  rw [norm_div, ha₆, div_self hqpos.ne']

/-- `π = √q` in the canonical valuation ring. -/
def piO : canonicalValuationSubring (K h27 D w) :=
  ⟨sqrtQ h27 D htwo w z, (mem_O_iff h27 D w _).2 (norm_sqrtQ_lt_one h27 D htwo w hw hb z).le⟩

/-- `b₄ = a₄(q)/q`. -/
def b₄O : canonicalValuationSubring (K h27 D w) :=
  ⟨(tateParam h27 D w hw).a₄ / ((tateParam h27 D w hw).q : K h27 D w),
    (mem_O_iff h27 D w _).2 (norm_b₄_le h27 D w hw)⟩

/-- `b₆ = a₆(q)/q`. -/
def b₆O : canonicalValuationSubring (K h27 D w) :=
  ⟨(tateParam h27 D w hw).a₆ / ((tateParam h27 D w hw).q : K h27 D w),
    (mem_O_iff h27 D w _).2 (norm_b₆_eq h27 D w hw).le⟩

/-- **The ORIGINAL Tate form**: the original change of variables to `E_q`, with `π = z^ℓ = √q`. -/
def originalTateForm :
    TateForm (canonicalValuationSubring (K h27 D w)) (localCurve h27 D w).E where
  C := modelChange h27 D w hw
  π := piO h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z
  b₄ := b₄O h27 D w hw
  b₆ := b₆O h27 D w hw
  π_ne_zero := fun h => sqrtQ_ne_zero h27 D htwo w z (congrArg Subtype.val h)
  π_mem := by
    intro hu
    have h1 := norm_unit_eq_one h27 D w hu.unit
    rw [IsUnit.unit_spec] at h1
    exact (norm_sqrtQ_lt_one h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z).ne h1
  a₁ := by rw [modelChange_smul]; rfl
  a₂ := by rw [modelChange_smul]; rfl
  a₃ := by rw [modelChange_smul]; rfl
  a₄ := by
    rw [modelChange_smul]
    change (tateParam h27 D w hw).a₄ = sqrtQ h27 D htwo w z ^ 2 *
      ((tateParam h27 D w hw).a₄ / ((tateParam h27 D w hw).q : K h27 D w))
    rw [sqrtQ_sq h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z,
      mul_div_cancel₀ _ (tateParam h27 D w hw).q.ne_zero]
  a₆ := by
    rw [modelChange_smul]
    change (tateParam h27 D w hw).a₆ = sqrtQ h27 D htwo w z ^ 2 *
      ((tateParam h27 D w hw).a₆ / ((tateParam h27 D w hw).q : K h27 D w))
    rw [sqrtQ_sq h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z,
      mul_div_cancel₀ _ (tateParam h27 D w hw).q.ne_zero]

theorem originalTateForm_C :
    (originalTateForm h27 D htwo w hw z).C = modelChange h27 D w hw := rfl

/-- `b₆ = a₆(q)/q` is a unit of the canonical valuation ring. -/
theorem originalTateForm_b₆_isUnit : IsUnit (originalTateForm h27 D htwo w hw z).b₆ := by
  have hb := D.V.isBadPlace_sectFin hw
  have hne : (b₆O h27 D w hw : K h27 D w) ≠ 0 := by
    intro h
    have := norm_b₆_eq h27 D w hw
    change ‖(b₆O h27 D w hw : K h27 D w)‖ = 1 at this
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hinv : ‖(b₆O h27 D w hw : K h27 D w)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    change ‖(b₆O h27 D w hw : K h27 D w)‖⁻¹ ≤ 1
    have := norm_b₆_eq h27 D w hw
    change ‖(b₆O h27 D w hw : K h27 D w)‖ = 1 at this
    rw [this, inv_one]
  exact (Units.mkOfMulEqOne _ ⟨_, (mem_O_iff h27 D w _).2 hinv⟩
    (Subtype.ext (mul_inv_cancel₀ hne))).isUnit

end Iut.SourceFaithful.GateATateModel

/-! ### The graph character -/

namespace Iut.SourceFaithful.GateAGraphCharacter

open NumberField ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualThetaKummerSourceTypes GateATateModel

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w))

/-- The deck character of the Tate `ℤ`-cover `X₀` on the ORIGINAL `Π_X`. -/
abbrev deckCharacter : (nativeAffine h27 D w).canonicalTemperedPi1 →* Multiplicative ℤ :=
  presCharacter (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
    (originalTateForm h27 D htwo w hw z) (nativeAffine h27 D w) (nativeAffine_eq h27 D w)

/-- The deck character of `X₀` on the original `Π_X` is nontrivial (Theorem B). -/
theorem deckCharacter_exists_ne_one : ∃ α, deckCharacter h27 D htwo w hw z α ≠ 1 :=
  presCharacter_exists_ne_one _ _ _ _
    (Iut.Anabelian.AdicCompletion.exists_prime_canonical (D.V.sectFin w).maximalIdeal)
    (originalTateForm_b₆_isUnit h27 D htwo w hw z) _ _

/-- **Premise `C`: the graph character on the ORIGINAL `Π_X`**, the deck character of the Tate
`ℤ`-cover normalized by `nℤ ≅ ℤ`. -/
def graphCharacter : GraphCharacter h27 D w where
  bad := hw
  character := normalized (deckCharacter h27 D htwo w hw z)
    (deckCharacter_exists_ne_one h27 D htwo w hw z)
  continuous_character := normalized_continuous _ (deckCharacter_exists_ne_one h27 D htwo w hw z)
    (presCharacter_continuous _ _ _ _ _ (nativeAffine_eq h27 D w))
  surjective_character := normalized_surjective _ (deckCharacter_exists_ne_one h27 D htwo w hw z)

/-- **`Π_Y = ker C` is the kernel of the deck character of the Tate `ℤ`-cover `X₀`.** -/
theorem graphCharacter_ker :
    (graphCharacter h27 D htwo w hw z).character.ker =
      (presCharacter (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
        (originalTateForm h27 D htwo w hw z) (nativeAffine h27 D w)
        (nativeAffine_eq h27 D w)).ker :=
  normalized_ker _ (deckCharacter_exists_ne_one h27 D htwo w hw z)

end Iut.SourceFaithful.GateAGraphCharacter

#print axioms Iut.SourceFaithful.GateAGraphCharacter.graphCharacter
#print axioms Iut.SourceFaithful.GateAGraphCharacter.graphCharacter_ker
#print axioms Iut.SourceFaithful.GateATateModel.originalTateForm
