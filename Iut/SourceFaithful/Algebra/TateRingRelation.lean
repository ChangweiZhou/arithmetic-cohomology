
import Iut.SourceFaithful.Algebra.TateFractionMorphism
import Mathlib

/-!
# From Laurent injectivity to the ring-level Tate Weierstrass relation

Isolated kernel (namespace `GateAKernels.TateRing`). All statements are algebraic and are
proved for arbitrary rings/algebras; they are instantiated with `A_K = A[1/r]`, `L = L_Q`,
`Φ_K`, the annulus points `U`, and the pinned Tate data.

* `awayMap_injective`: injectivity of `Φ : A → L⁰` passes to `A[1/r] → L⁰[1/Φ r]`.
* `ringRel`, `ringRel_of_cubic`: the cleared relation
  `a·SY² + a·Θ·SX·SY = SX³ + a₄a²Θ⁴SX + a₆a³Θ⁶`, and its pointwise validity for
  `SX = a·X·θ²`, `SY = a·Y·θ³` with `(X,Y)` on the Tate cubic.
* `ringRel_of_eval`: the relation inside `A_K`, from injectivity of `Φ_K` and *joint
  injectivity of evaluation on all points of `U`* (an explicit hypothesis: it is the analytic
  uniqueness theorem, which is not formalized here).
* `tateMap`: the `K`-algebra map from the Tate Weierstrass coordinate ring to `A_K[1/Θ]`,
  `X ↦ SX/(aΘ²)`, `Y ↦ SY/(aΘ³)`; only `Θ` is inverted.
* `isUnit_theta_iff`, `away_theta_isLocalization_away_H`: with `C_Q·H = -x·Θ`, `x·y = Q`,
  `Q, C_Q` units, inverting `Θ` is the same as inverting `H`.
-/



namespace GateAKernels.TateRing

open GateAKernels.TateFraction

/-! ### Localization preserves injectivity -/

/-- If `Φ : A → B` is injective, so is the induced map `A[1/r] → B[1/Φ r]`. -/
theorem awayMap_injective {A B : Type*} [CommRing A] [CommRing B] (Φ : A →+* B)
    (hΦ : Function.Injective Φ) (r : A) :
    Function.Injective
      (IsLocalization.Away.map (Localization.Away r) (Localization.Away (Φ r)) Φ r) := by
  have : IsLocalization ((Submonoid.powers r).map Φ) (Localization.Away (Φ r)) := by
    rw [Submonoid.map_powers]; infer_instance
  exact IsLocalization.map_injective_of_injective (Submonoid.powers r) (Localization.Away r) _ hΦ

variable {K : Type*} [Field K]

/-- The Tate Weierstrass curve `Y² + XY = X³ + a₄X + a₆` (`a₁ = 1`, `a₂ = a₃ = 0`). -/
def tateCurve (a4 a6 : K) : WeierstrassCurve K := ⟨1, 0, 0, a4, a6⟩

/-- The cleared ring relation
`a·SY² + a·Θ·SX·SY - (SX³ + a₄a²·Θ⁴·SX + a₆a³·Θ⁶)`. -/
def ringRel {S : Type*} [CommRing S] [Algebra K S] (a a4 a6 : K) (SX SY Θ : S) : S :=
  algebraMap K S a * SY ^ 2 + algebraMap K S a * Θ * SX * SY
    - (SX ^ 3 + algebraMap K S (a4 * a ^ 2) * Θ ^ 4 * SX + algebraMap K S (a6 * a ^ 3) * Θ ^ 6)

theorem map_ringRel {S T : Type*} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (g : S →ₐ[K] T) (a a4 a6 : K) (SX SY Θ : S) :
    g (ringRel a a4 a6 SX SY Θ) = ringRel a a4 a6 (g SX) (g SY) (g Θ) := by
  simp [ringRel, map_sub, map_add, map_mul, map_pow, AlgHom.commutes]

/-- Pointwise algebra: if `Y² + XY = X³ + a₄X + a₆` then `(a·X·θ², a·Y·θ³, θ)` satisfies the
cleared relation (indeed `ringRel = a³θ⁶ · (Y² + XY - X³ - a₄X - a₆)`). -/
theorem ringRel_of_cubic {F : Type*} [CommRing F] [Algebra K F] (a a4 a6 : K) (X Y θ : F)
    (h : Y ^ 2 + X * Y = X ^ 3 + algebraMap K F a4 * X + algebraMap K F a6) :
    ringRel a a4 a6 (algebraMap K F a * X * θ ^ 2) (algebraMap K F a * Y * θ ^ 3) θ = 0 := by
  have e : ringRel a a4 a6 (algebraMap K F a * X * θ ^ 2) (algebraMap K F a * Y * θ ^ 3) θ =
      algebraMap K F a ^ 3 * θ ^ 6 *
        (Y ^ 2 + X * Y - (X ^ 3 + algebraMap K F a4 * X + algebraMap K F a6)) := by
    simp only [ringRel, map_mul, map_pow]; ring
  rw [e, h, sub_self, mul_zero]

/-- The ring relation transported back along an injective algebra map. -/
theorem ringRel_of_injective {S T : Type*} [CommRing S] [Algebra K S] [CommRing T]
    [Algebra K T] (g : S →ₐ[K] T) (hg : Function.Injective g) (a a4 a6 : K) (SX SY Θ : S)
    (h : ringRel a a4 a6 (g SX) (g SY) (g Θ) = 0) : ringRel a a4 a6 SX SY Θ = 0 := by
  apply hg
  rw [map_ringRel, h, map_zero]

/-- **TASK 2, ring relation inside `A_K`.**
`Φ_K : A_K → L` injective (from TASK 1), `ev : L → (U → K)` evaluation at all points of `U`
(the `K`-rational annulus points off `Q^ℤ`), assumed jointly injective (`hev`: the analytic
Laurent uniqueness theorem, an explicit hypothesis here). If the evaluations of
`Φ_K SX, Φ_K SY, Φ_K Θ` are `a·X·θ², a·Y·θ³, θ` and `(X,Y)` satisfies the Tate cubic at every
point of `U`, then `a·SY² + a·Θ·SX·SY = SX³ + a₄a²Θ⁴SX + a₆a³Θ⁶` holds in `A_K`. -/
theorem ringRel_of_eval {AK L U : Type*} [CommRing AK] [Algebra K AK] [CommRing L] [Algebra K L]
    (ΦK : AK →ₐ[K] L) (hΦ : Function.Injective ΦK)
    (ev : L →ₐ[K] (U → K)) (hev : Function.Injective ev)
    (a a4 a6 : K) (SX SY Θ : AK) (Xf Yf θf : U → K)
    (hcurve : ∀ u, Yf u ^ 2 + Xf u * Yf u = Xf u ^ 3 + a4 * Xf u + a6)
    (hSX : ev (ΦK SX) = fun u => a * Xf u * θf u ^ 2)
    (hSY : ev (ΦK SY) = fun u => a * Yf u * θf u ^ 3)
    (hΘ : ev (ΦK Θ) = θf) :
    ringRel a a4 a6 SX SY Θ = 0 := by
  refine ringRel_of_injective ((ev.comp ΦK)) (hev.comp hΦ) a a4 a6 SX SY Θ ?_
  simp only [AlgHom.comp_apply, hSX, hSY, hΘ]
  funext u
  have := ringRel_of_cubic (F := K) a a4 a6 (Xf u) (Yf u) (θf u) (by
    simpa using hcurve u)
  simpa [ringRel] using this

/-! ### The Weierstrass map on the generic open `Θ ≠ 0` -/

section WeierstrassMap

variable {AK : Type*} [CommRing AK] [Algebra K AK]

/-- `X = SX/(aΘ²)` in `A_K[1/Θ]`. -/
noncomputable def xVal (a : K) (SX Θ : AK) : Localization.Away Θ :=
  algebraMap AK _ SX * algebraMap K _ a⁻¹ * IsLocalization.Away.invSelf Θ ^ 2

/-- `Y = SY/(aΘ³)` in `A_K[1/Θ]`. -/
noncomputable def yVal (a : K) (SY Θ : AK) : Localization.Away Θ :=
  algebraMap AK _ SY * algebraMap K _ a⁻¹ * IsLocalization.Away.invSelf Θ ^ 3

/-- Clearing identity in any `K`-algebra: if `D·t = 1` and `a ≠ 0`,
`a³D⁶ · cubic(sx·a⁻¹t², sy·a⁻¹t³) = ringRel(sx, sy, D)`. -/
theorem clearing_aux {L : Type*} [CommRing L] [Algebra K L] (a a4 a6 : K) (ha : a ≠ 0)
    (sx sy D t : L) (hu : D * t = 1) :
    algebraMap K L (a ^ 3) * D ^ 6 *
        cubicAt (tateCurve a4 a6) (sx * algebraMap K L a⁻¹ * t ^ 2)
          (sy * algebraMap K L a⁻¹ * t ^ 3) = ringRel a a4 a6 sx sy D := by
  have hai : algebraMap K L a * algebraMap K L a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  simp only [cubicAt, ringRel, tateCurve, map_one, map_zero, map_mul, map_pow]
  calc algebraMap K L a ^ 3 * D ^ 6 *
        ((sy * algebraMap K L a⁻¹ * t ^ 3) ^ 2
          + 1 * (sx * algebraMap K L a⁻¹ * t ^ 2) * (sy * algebraMap K L a⁻¹ * t ^ 3)
          + 0 * (sy * algebraMap K L a⁻¹ * t ^ 3)
          - ((sx * algebraMap K L a⁻¹ * t ^ 2) ^ 3
            + 0 * (sx * algebraMap K L a⁻¹ * t ^ 2) ^ 2
            + algebraMap K L a4 * (sx * algebraMap K L a⁻¹ * t ^ 2) + algebraMap K L a6))
      = algebraMap K L a * sy ^ 2 * (algebraMap K L a * algebraMap K L a⁻¹) ^ 2 * (D * t) ^ 6
          + algebraMap K L a * D * sx * sy * (algebraMap K L a * algebraMap K L a⁻¹) ^ 2
            * (D * t) ^ 5
          - (sx ^ 3 * (algebraMap K L a * algebraMap K L a⁻¹) ^ 3 * (D * t) ^ 6
            + algebraMap K L a4 * algebraMap K L a ^ 2 * D ^ 4 * sx
              * (algebraMap K L a * algebraMap K L a⁻¹) * (D * t) ^ 2
            + algebraMap K L a6 * algebraMap K L a ^ 3 * D ^ 6) := by ring
    _ = _ := by rw [hu, hai]; ring

theorem clearing (a a4 a6 : K) (ha : a ≠ 0) (SX SY Θ : AK) :
    algebraMap K (Localization.Away Θ) (a ^ 3) * algebraMap AK _ Θ ^ 6 *
        cubicAt (tateCurve a4 a6) (xVal a SX Θ) (yVal a SY Θ) =
      algebraMap AK _ (ringRel a a4 a6 SX SY Θ) := by
  rw [xVal, yVal, clearing_aux a a4 a6 ha _ _ _ _ (IsLocalization.Away.mul_invSelf Θ)]
  exact (map_ringRel (IsScalarTower.toAlgHom K AK (Localization.Away Θ)) a a4 a6 SX SY Θ).symm

/-- On `A_K[1/Θ]`, `(SX/(aΘ²), SY/(aΘ³))` lies on the Tate cubic iff the image of the ring
relation vanishes there. -/
theorem cubicAt_val_eq_zero_iff (a a4 a6 : K) (ha : a ≠ 0) (SX SY Θ : AK) :
    cubicAt (tateCurve a4 a6) (xVal a SX Θ) (yVal a SY Θ) = 0 ↔
      algebraMap AK (Localization.Away Θ) (ringRel a a4 a6 SX SY Θ) = 0 := by
  have hu : IsUnit (algebraMap K (Localization.Away Θ) (a ^ 3) *
      algebraMap AK (Localization.Away Θ) Θ ^ 6) :=
    ((isUnit_iff_ne_zero.2 (pow_ne_zero 3 ha)).map _).mul
      ((IsLocalization.Away.algebraMap_isUnit Θ).pow 6)
  rw [← hu.mul_right_eq_zero, clearing a a4 a6 ha]

/-- **The Tate Weierstrass map on the generic open.** From the ring relation in `A_K`, the
`K`-algebra map `K[X,Y]/(Y² + XY - X³ - a₄X - a₆) → A_K[1/Θ]`,
`X ↦ SX/(aΘ²)`, `Y ↦ SY/(aΘ³)`. Only `Θ` is inverted. -/
noncomputable def tateMap (a a4 a6 : K) (ha : a ≠ 0) (SX SY Θ : AK)
    (h : ringRel a a4 a6 SX SY Θ = 0) :
    (tateCurve a4 a6).toAffine.CoordinateRing →ₐ[K] Localization.Away Θ :=
  liftPoint (tateCurve a4 a6) (xVal a SX Θ) (yVal a SY Θ)
    ((cubicAt_val_eq_zero_iff a a4 a6 ha SX SY Θ).2 (by rw [h, map_zero]))

@[simp] theorem tateMap_x (a a4 a6 : K) (ha : a ≠ 0) (SX SY Θ : AK)
    (h : ringRel a a4 a6 SX SY Θ = 0) :
    tateMap a a4 a6 ha SX SY Θ h (xGen (tateCurve a4 a6)) = xVal a SX Θ := liftPoint_xGen ..

@[simp] theorem tateMap_y (a a4 a6 : K) (ha : a ≠ 0) (SX SY Θ : AK)
    (h : ringRel a a4 a6 SX SY Θ = 0) :
    tateMap a a4 a6 ha SX SY Θ h (yGen (tateCurve a4 a6)) = yVal a SY Θ := liftPoint_yGen ..

/-- Uniqueness: any `K`-algebra map with these values is `tateMap`. -/
theorem tateMap_unique (a a4 a6 : K) (ha : a ≠ 0) (SX SY Θ : AK)
    (h : ringRel a a4 a6 SX SY Θ = 0)
    (g : (tateCurve a4 a6).toAffine.CoordinateRing →ₐ[K] Localization.Away Θ)
    (hx : g (xGen (tateCurve a4 a6)) = xVal a SX Θ)
    (hy : g (yGen (tateCurve a4 a6)) = yVal a SY Θ) :
    g = tateMap a a4 a6 ha SX SY Θ h :=
  algHom_ext _ (by simp [hx]) (by simp [hy])

/-- Existence criterion when `A_K → A_K[1/Θ]` is injective (e.g. `Θ` a nonzerodivisor):
such a map exists iff the ring relation holds in `A_K`. -/
theorem exists_tateMap_iff (a a4 a6 : K) (ha : a ≠ 0) (SX SY Θ : AK)
    (hinj : Function.Injective (algebraMap AK (Localization.Away Θ))) :
    (∃ g : (tateCurve a4 a6).toAffine.CoordinateRing →ₐ[K] Localization.Away Θ,
        g (xGen (tateCurve a4 a6)) = xVal a SX Θ ∧ g (yGen (tateCurve a4 a6)) = yVal a SY Θ) ↔
      ringRel a a4 a6 SX SY Θ = 0 := by
  constructor
  · rintro ⟨g, hx, hy⟩
    have := cubicAt_map (tateCurve a4 a6) g
    rw [hx, hy, cubicAt_val_eq_zero_iff a a4 a6 ha] at this
    exact (map_eq_zero_iff _ hinj).1 this
  · intro h
    exact ⟨tateMap a a4 a6 ha SX SY Θ h, by simp, by simp⟩

end WeierstrassMap

/-! ### Comparing `Θ` with a cusp product `H` -/

/-- With `x·y = Q`, `Q` and `C_Q` units and the exact identity `C_Q·H = -x·Θ`
(no sign, monomial or Euler constant dropped), `Θ` is a unit iff `H` is. -/
theorem isUnit_theta_iff {S : Type*} [CommRing S] (x y Q CQ Θ H : S) (hxy : x * y = Q)
    (hQ : IsUnit Q) (hC : IsUnit CQ) (hH : CQ * H = -(x * Θ)) : IsUnit Θ ↔ IsUnit H := by
  have hx : IsUnit x := isUnit_of_mul_isUnit_left (hxy ▸ hQ)
  have e1 : IsUnit (CQ * H) ↔ IsUnit H := by rw [IsUnit.mul_iff]; exact ⟨And.right, fun h => ⟨hC, h⟩⟩
  have e2 : IsUnit (-(x * Θ)) ↔ IsUnit Θ := by
    rw [IsUnit.neg_iff, IsUnit.mul_iff]; exact ⟨And.right, fun h => ⟨hx, h⟩⟩
  rw [← e1, hH, e2]

/-- Under the same identity, `Θ` and `H` are associated, so `S[1/Θ]` is also the localization
away from `H`: the generic open `Θ ≠ 0` is the cusp complement `H ≠ 0`, no extra divisor. -/
theorem away_theta_isLocalization_away_H {S : Type*} [CommRing S] (x y Q CQ Θ H : S)
    (hxy : x * y = Q) (hQ : IsUnit Q) (hC : IsUnit CQ) (hH : CQ * H = -(x * Θ)) :
    IsLocalization.Away H (Localization.Away Θ) := by
  have hx : IsUnit x := isUnit_of_mul_isUnit_left (hxy ▸ hQ)
  have hassoc : Associated Θ H := by
    obtain ⟨c, hc⟩ := hC
    refine ⟨-(hx.unit * c⁻¹), ?_⟩
    have : H = c⁻¹ * (CQ * H) := by rw [← hc, Units.inv_mul_cancel_left]
    rw [this, hH]
    simp only [Units.val_neg, Units.val_mul, IsUnit.unit_spec]
    ring
  exact IsLocalization.Away.of_associated hassoc

end GateAKernels.TateRing

-- Local pinned-toolchain declaration audits.
#print axioms GateAKernels.TateRing.awayMap_injective
#print axioms GateAKernels.TateRing.tateCurve
#print axioms GateAKernels.TateRing.ringRel
#print axioms GateAKernels.TateRing.map_ringRel
#print axioms GateAKernels.TateRing.ringRel_of_cubic
#print axioms GateAKernels.TateRing.ringRel_of_injective
#print axioms GateAKernels.TateRing.ringRel_of_eval
#print axioms GateAKernels.TateRing.xVal
#print axioms GateAKernels.TateRing.yVal
#print axioms GateAKernels.TateRing.clearing_aux
#print axioms GateAKernels.TateRing.clearing
#print axioms GateAKernels.TateRing.cubicAt_val_eq_zero_iff
#print axioms GateAKernels.TateRing.tateMap
#print axioms GateAKernels.TateRing.tateMap_unique
#print axioms GateAKernels.TateRing.exists_tateMap_iff
#print axioms GateAKernels.TateRing.isUnit_theta_iff
#print axioms GateAKernels.TateRing.away_theta_isLocalization_away_H
