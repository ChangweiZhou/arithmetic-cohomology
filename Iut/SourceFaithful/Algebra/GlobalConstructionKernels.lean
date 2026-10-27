import Iut.SourceFaithful.Algebra.RootCompletionKernel
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Gate A, global work packages: the formally checkable algebraic kernels

Self-contained Lean 4.28 / Mathlib kernels supporting `GateA_GlobalPackages_Report.md`.
Nothing here constructs the original source objects (Tate curve, `L_N`, `Z_N`, `[Spec R/A]`,
`E`, `hJoint`); see the report for what is and is not discharged.

* **Package 2 (completed unit-open transport).** `completionMap_id`, `completionEquiv`:
  completion of a ring isomorphism carrying the ideal of definition onto the ideal of
  definition.  `awayUnitEquiv`, `completedAwayUnitEquiv`: the transport
  `D(s) = D(u * s)` for a unit `u`, as the completion of the localization equivalence,
  with the extended ideals tracked (`map_awayUnitEquiv_ideal`) and its values on base elements
  and on the inverted generator in **both** directions.  K2 specialization:
  `RootData.completedAwayEquiv`, `RootData.bHat_eq_equiv_comp`, and the signed agreement read
  in the backward direction, `RootData.completedLocMap_signed1_eq`.
* **Package 2 (chain gluing).** `chain_gluing`: on any sheaf, a `ℤ`-indexed family of
  sections on opens `U i` with `U i ⊓ U j = ⊥` for `|i - j| ≥ 2` that agree on adjacent overlaps
  glues to a unique section on `⨆ U i`; agreement on equal, both adjacent orientations and
  nonadjacent pairs is *derived*.
* **Package 3 (theta power transport).** `thetaPow_shift`, `thetaPow_sq_shift`,
  `thetaCoeff_shift`.
* **Package 8 (scalar residual identity).** `node_ratio_formula`,
  `node_scalar_identity_general`, `node_scalar_identity` (for odd `ℓ`) and the
  counterexample `node_scalar_identity_fails_even` for even `ℓ`, odd `j`.
-/

noncomputable section

namespace GateAKernels.Global

open GateAKernels.Task2

/-! ## Package 2: completion of ring isomorphisms -/

section CompletionEquiv

variable {R S : Type*} [CommRing R] [CommRing S]

theorem completionMap_id (I : Ideal R) (h : I.map (RingHom.id R) ≤ I) :
    completionMap I I (RingHom.id R) h = RingHom.id _ := by
  symm
  exact eq_completionMap_of_levels I I _ h _ (fun _ => RingHom.id _) (fun _ _ => rfl)
    (fun _ _ => rfl)

theorem map_symm_eq_of_map_eq (I : Ideal R) (J : Ideal S) (e : R ≃+* S)
    (hI : I.map (e : R →+* S) = J) : J.map (e.symm : S →+* R) = I := by
  rw [← hI, Ideal.map_map]
  have : (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R := by ext; simp
  rw [this, Ideal.map_id]

/-- Completion of a ring isomorphism `e` with `I.map e = J`. -/
noncomputable def completionEquiv (I : Ideal R) (J : Ideal S) (e : R ≃+* S)
    (hI : I.map (e : R →+* S) = J) : AdicCompletion I R ≃+* AdicCompletion J S :=
  RingEquiv.ofRingHom (completionMap I J e (le_of_eq hI))
    (completionMap J I e.symm (le_of_eq (map_symm_eq_of_map_eq I J e hI)))
    (by
      rw [← completionMap_comp, ← completionMap_id J (by rw [Ideal.map_id])]
      · exact completionMap_congr _ _ _ _ (by ext; simp) _
      · have : (e : R →+* S).comp (e.symm : S →+* R) = RingHom.id S := by ext; simp
        rw [this, Ideal.map_id])
    (by
      rw [← completionMap_comp, ← completionMap_id I (by rw [Ideal.map_id])]
      · exact completionMap_congr _ _ _ _ (by ext; simp) _
      · have : (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R := by ext; simp
        rw [this, Ideal.map_id])

@[simp] theorem completionEquiv_apply (I : Ideal R) (J : Ideal S) (e : R ≃+* S)
    (hI : I.map (e : R →+* S) = J) (x : AdicCompletion I R) :
    completionEquiv I J e hI x = completionMap I J e (le_of_eq hI) x := rfl

theorem completionEquiv_toRingHom (I : Ideal R) (J : Ideal S) (e : R ≃+* S)
    (hI : I.map (e : R →+* S) = J) :
    (completionEquiv I J e hI : AdicCompletion I R →+* AdicCompletion J S) =
      completionMap I J e (le_of_eq hI) := rfl

theorem completionEquiv_of (I : Ideal R) (J : Ideal S) (e : R ≃+* S)
    (hI : I.map (e : R →+* S) = J) (r : R) :
    completionEquiv I J e hI (AdicCompletion.of I R r) = AdicCompletion.of J S (e r) :=
  completionMap_of _ _ _ _ r

end CompletionEquiv

/-! ## Package 2: unit-open transport `D(s) = D(u * s)` -/

section UnitOpen

variable {A : Type*} [CommRing A] (s u : A) (hu : IsUnit u)
include hu

theorem associated_unit_mul : Associated s (u * s) :=
  ⟨hu.unit, by rw [mul_comm]; rfl⟩

/-- The localization equivalence `A[s⁻¹] ≃ A[(u * s)⁻¹]` for a unit `u`. -/
noncomputable def awayUnitEquiv : Localization.Away s ≃ₐ[A] Localization.Away (u * s) :=
  haveI : IsLocalization.Away s (Localization.Away (u * s)) :=
    IsLocalization.Away.of_associated (associated_unit_mul s u hu).symm
  IsLocalization.algEquiv (Submonoid.powers s) _ _

theorem awayUnitEquiv_algebraMap (a : A) :
    awayUnitEquiv s u hu (algebraMap A _ a) = algebraMap A _ a :=
  (awayUnitEquiv s u hu).commutes a

/-- Value on the inverted generator: `1/s ↦ u · 1/(u s)`. -/
theorem awayUnitEquiv_invSelf :
    awayUnitEquiv s u hu (IsLocalization.Away.invSelf s) =
      algebraMap A _ u * IsLocalization.Away.invSelf (u * s) := by
  have hs : IsUnit (algebraMap A (Localization.Away (u * s)) s) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (u * s)) (u * s)
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  apply hs.mul_left_cancel
  rw [← awayUnitEquiv_algebraMap s u hu s, ← map_mul, IsLocalization.Away.mul_invSelf, map_one,
    awayUnitEquiv_algebraMap, ← mul_assoc, ← map_mul, mul_comm s u, IsLocalization.Away.mul_invSelf]

/-- Backward direction on the inverted generator: `1/(u s) ↦ u⁻¹ · 1/s`. -/
theorem awayUnitEquiv_symm_invSelf :
    (awayUnitEquiv s u hu).symm (IsLocalization.Away.invSelf (u * s)) =
      algebraMap A _ (↑hu.unit⁻¹ : A) * IsLocalization.Away.invSelf s := by
  apply (awayUnitEquiv s u hu).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, awayUnitEquiv_algebraMap, awayUnitEquiv_invSelf,
    ← mul_assoc, ← map_mul, IsUnit.val_inv_mul hu, map_one, one_mul]

/-- The extended ideals of definition correspond. -/
theorem map_awayUnitEquiv_ideal (I : Ideal A) :
    (I.map (algebraMap A (Localization.Away s))).map
        ((awayUnitEquiv s u hu).toRingEquiv : Localization.Away s →+* Localization.Away (u * s)) =
      I.map (algebraMap A (Localization.Away (u * s))) := by
  rw [Ideal.map_map]
  congr 1
  ext a
  exact awayUnitEquiv_algebraMap s u hu a

/-- **Completed unit-open transport**: the adic completion of `A[s⁻¹]` at the extended ideal
is isomorphic to that of `A[(u s)⁻¹]`, as the completion of the localization equivalence. -/
noncomputable def completedAwayUnitEquiv (I : Ideal A) :
    AdicCompletion (I.map (algebraMap A (Localization.Away s))) (Localization.Away s) ≃+*
      AdicCompletion (I.map (algebraMap A (Localization.Away (u * s)))) (Localization.Away (u * s)) :=
  completionEquiv _ _ (awayUnitEquiv s u hu).toRingEquiv (map_awayUnitEquiv_ideal s u hu I)

theorem completedAwayUnitEquiv_of_algebraMap (I : Ideal A) (a : A) :
    completedAwayUnitEquiv s u hu I (AdicCompletion.of _ _ (algebraMap A _ a)) =
      AdicCompletion.of _ _ (algebraMap A _ a) := by
  rw [completedAwayUnitEquiv, completionEquiv_of]
  exact congrArg _ (awayUnitEquiv_algebraMap s u hu a)

theorem completedAwayUnitEquiv_of_invSelf (I : Ideal A) :
    completedAwayUnitEquiv s u hu I (AdicCompletion.of _ _ (IsLocalization.Away.invSelf s)) =
      AdicCompletion.of _ _ (algebraMap A _ u * IsLocalization.Away.invSelf (u * s)) := by
  rw [completedAwayUnitEquiv, completionEquiv_of]
  exact congrArg _ (awayUnitEquiv_invSelf s u hu)

theorem completedAwayUnitEquiv_symm_of_invSelf (I : Ideal A) :
    (completedAwayUnitEquiv s u hu I).symm
        (AdicCompletion.of _ _ (IsLocalization.Away.invSelf (u * s))) =
      AdicCompletion.of _ _ (algebraMap A _ (↑hu.unit⁻¹ : A) * IsLocalization.Away.invSelf s) := by
  apply (completedAwayUnitEquiv s u hu I).injective
  rw [RingEquiv.apply_symm_apply, completedAwayUnitEquiv, completionEquiv_of,
    ← awayUnitEquiv_symm_invSelf s u hu]
  exact congrArg _ ((awayUnitEquiv s u hu).apply_symm_apply _).symm

end UnitOpen

/-! ## Package 2: K2 specialization of the completed transport -/

namespace Task2Ext

open GateAKernels.Task2.RootData

variable {R0 R1 S : Type*} [CommRing R0] [CommRing R1] [CommRing S]
variable (D : GateAKernels.Task2.RootData R0 R1 S) (I0 : Ideal R0) (I1 : Ideal R1) (J : Ideal S)

/-- The completed comparison of opens `D(b xi1) = D(f xi0)` is a ring isomorphism of the
adic completions at the extended ideals (completion of the localization equivalence). -/
noncomputable def completedAwayEquiv (hT : IsUnit D.T) :
    AdicCompletion (J.map (algebraMap S (Localization.Away (D.b D.xi1))))
        (Localization.Away (D.b D.xi1)) ≃+* AdicCompletion (D.JL J) D.L :=
  completionEquiv _ _ (D.awayEquiv hT).toRingEquiv (D.map_awayEquiv_ideal hT J)

/-- `bHat` is the completed isomorphism of opens composed with the completed localization lift. -/
theorem bHat_eq_equiv_comp (hb : I1.map D.b ≤ J) (hT : IsUnit D.T) :
    D.bHat I1 J hb =
      (completedAwayEquiv D J hT : _ →+* _).comp (completedLocMap D.b D.xi1 I1 J hb) :=
  D.bHat_eq_comp I1 J hb hT

/-- Signed agreement read in the backward direction: the completed localization lift of `b`
sends the completed `tau1/xi1` to the transport (by the inverse completed isomorphism of opens)
of the completed forward value of `tau0/xi0`. -/
theorem completedLocMap_signed1_eq (hf : I0.map D.f ≤ J) (hb : I1.map D.b ≤ J)
    (hT : IsUnit D.T) :
    completedLocMap D.b D.xi1 I1 J hb (D.completedSigned1 I1) =
      (completedAwayEquiv D J hT).symm (D.fHat I0 J hf (D.completedSigned0 I0)) := by
  rw [D.fHat_completedSigned0_eq_bHat_completedSigned1 I0 I1 J hf hb, bHat_eq_equiv_comp D I1 J hb hT,
    RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]

end Task2Ext

/-! ## Package 2: gluing along an infinite chain cover -/

section ChainGluing

open TopologicalSpace CategoryTheory Opposite

universe u v w x y

variable {C : Type u} [Category.{v} C] {FC : C → C → Type w} {CC : C → Type x}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
  [Limits.HasLimitsOfSize.{y, y} C] [(forget C).ReflectsIsomorphisms]
  [Limits.PreservesLimitsOfSize.{y, y} (forget C)]

/-- Sections of a sheaf over an empty open form a subsingleton. -/
theorem subsingleton_sections_of_eq_bot {X : TopCat.{y}} (F : TopCat.Sheaf C X) {W : Opens X}
    (hW : W = ⊥) : Subsingleton (ToType (F.val.obj (op W))) :=
  ⟨fun a b => F.eq_of_locally_eq' (ι := PEmpty.{1}) (fun e => e.elim) W (fun e => e.elim)
    (by simp [hW]) a b (fun e => e.elim)⟩

/-- **Chain gluing.** Sections on a `ℤ`-indexed chain of opens (nonadjacent members disjoint),
agreeing on each adjacent overlap `U i ⊓ U (i+1)`, glue to a *unique* section on `⨆ i, U i`.
Pairwise compatibility in all cases (equal, both adjacent orientations, nonadjacent) is derived. -/
theorem chain_gluing {X : TopCat.{y}} (F : TopCat.Sheaf C X) (U : ℤ → Opens X)
    (hdisj : ∀ i j : ℤ, 2 ≤ |i - j| → U i ⊓ U j = ⊥)
    (sf : ∀ i, ToType (F.val.obj (op (U i))))
    (hadj : ∀ i : ℤ, F.val.map (homOfLE inf_le_left : U i ⊓ U (i+1) ⟶ U i).op (sf i) =
        F.val.map (homOfLE inf_le_right : U i ⊓ U (i+1) ⟶ U (i+1)).op (sf (i+1))) :
    ∃! s, TopCat.Presheaf.IsGluing F.val U sf s := by
  apply F.existsUnique_gluing
  intro i j
  rcases lt_trichotomy (|i - j|) 2 with h | h | h
  · have : i = j ∨ j = i + 1 ∨ i = j + 1 := by
      rcases abs_lt.mp h with ⟨h1, h2⟩; omega
    rcases this with rfl | rfl | rfl
    · rfl
    · exact hadj i
    · have e : U (j+1) ⊓ U j ⟶ U j ⊓ U (j+1) := homOfLE (le_of_eq (inf_comm _ _))
      have h1 : (Opens.infLELeft (U (j+1)) (U j)) = e ≫ homOfLE inf_le_right :=
        Subsingleton.elim _ _
      have h2 : (Opens.infLERight (U (j+1)) (U j)) = e ≫ homOfLE inf_le_left :=
        Subsingleton.elim _ _
      rw [h1, h2, op_comp, op_comp, F.val.map_comp, F.val.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, hadj j]
  · exact (subsingleton_sections_of_eq_bot F (hdisj i j h.ge)).elim _ _
  · exact (subsingleton_sections_of_eq_bot F (hdisj i j h.le)).elim _ _

end ChainGluing

/-! ## Package 3: transport of a theta functional equation to `H(u) = θ(u^N)` -/

section Theta

variable {K : Type*} [Field K]

/-- If `θ (q w) = κ w^(-k) θ w` and `c ^ N = q`, then `H u := θ (u ^ N)` satisfies
`H (c u) = κ u^(-N k) H u`. -/
theorem thetaPow_shift (θ : K → K) (q c κ : K) (N : ℕ) (k : ℤ) (hc : c ^ N = q)
    (hθ : ∀ w ≠ 0, θ (q * w) = κ * w ^ (-k) * θ w) (u : K) (hu : u ≠ 0) :
    θ ((c * u) ^ N) = κ * u ^ (-((N : ℤ) * k)) * θ (u ^ N) := by
  rw [mul_pow, hc, hθ _ (pow_ne_zero _ hu), ← zpow_natCast, ← zpow_mul]
  ring_nf

theorem thetaPow_sq_shift (θ : K → K) (q c κ : K) (N : ℕ) (k : ℤ) (hc : c ^ N = q)
    (hθ : ∀ w ≠ 0, θ (q * w) = κ * w ^ (-k) * θ w) (u : K) (hu : u ≠ 0) :
    θ ((c * u) ^ N) ^ 2 = κ ^ 2 * u ^ (-(2 * (N : ℤ) * k)) * θ (u ^ N) ^ 2 := by
  rw [thetaPow_shift θ q c κ N k hc hθ u hu, mul_pow, mul_pow, ← zpow_natCast (u ^ _), ← zpow_mul]
  ring_nf

/-- Coefficient form of the functional equation of `θ(w) = Σ (-1)^n q^(n(n-1)/2) w^n`:
the coefficient of `w^n` in `θ(q w)` equals the coefficient of `w^n` in `-w⁻¹ θ(w)`. -/
theorem thetaCoeff_shift (q : K) (hq : q ≠ 0) (n : ℤ) :
    (-1 : K) ^ n * q ^ (n * (n - 1) / 2) * q ^ n =
      -((-1 : K) ^ (n + 1) * q ^ ((n + 1) * n / 2)) := by
  have e : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
    rw [show (n + 1) * n = n * (n - 1) + n * 2 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  rw [e, zpow_add₀ hq, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_one]
  ring

end Theta

/-! ## Package 8: the node scalar identity and its residual factors -/

section NodeScalar

variable {G : Type*}

/-- Chart coordinate of the fixed-`ℓ` node point: `x_j = v_j / r^j`, `v_j = τ^ℓ z^j`. -/
def nodeX [DivInvMonoid G] (τ z r : G) (ℓ : ℕ) (j : ℤ) : G := τ ^ (ℓ : ℤ) * z ^ j / r ^ j

/-- `tauAt j = r^((1-j)^2) * x_j^(2j-1)`. -/
def tauAt [DivInvMonoid G] (τ z r : G) (ℓ : ℕ) (j : ℤ) : G :=
  r ^ ((1 - j) ^ 2) * nodeX τ z r ℓ j ^ (2 * j - 1)

theorem node_ratio_formula [CommGroup G] (τ z r : G) (ℓ : ℕ) (j : ℤ) :
    tauAt τ z r ℓ 0 / tauAt τ z r ℓ j =
      r ^ (j ^ 2 + j) * τ ^ (-(2 * (ℓ : ℤ) * j)) * z ^ (j - 2 * j ^ 2) := by
  apply Additive.ofMul.injective
  simp only [tauAt, nodeX, ofMul_mul, ofMul_div, ofMul_zpow]
  module

/-- General form (in any commutative group, `m` playing the role of `-1`): the scalar identity
holds up to the explicit parity factor `m^(j(ℓ+1))`.  The half-period sign
`δ = z^ℓ / r^ℓ`, `δ² = 1`, is used (it is *not* erased), and `q = r^(2ℓ)` appears. -/
theorem node_scalar_identity_general [CommGroup G] (τ z r m : G) (ℓ : ℕ) (j : ℤ)
    (hτ : τ ^ 2 = m) (hm : m ^ 2 = 1) (hδ : (z ^ ℓ / r ^ ℓ) ^ 2 = 1) :
    m ^ j * (tauAt τ z r ℓ 0 / tauAt τ z r ℓ j) ^ (ℓ : ℤ) =
      m ^ (j * ((ℓ : ℤ) + 1)) * (r ^ (2 * ℓ)) ^ j * z ^ (-((ℓ : ℤ) * j ^ 2)) := by
  have key : m ^ j * (tauAt τ z r ℓ 0 / tauAt τ z r ℓ j) ^ (ℓ : ℤ) =
      m ^ (j * ((ℓ : ℤ) + 1)) * (r ^ (2 * ℓ)) ^ j * z ^ (-((ℓ : ℤ) * j ^ 2)) *
        ((τ ^ 2) ^ (-((ℓ : ℤ) ^ 2 * j)) * m ^ (-(j * ℓ)) *
          (z ^ ℓ / r ^ ℓ) ^ (-((j - 1) * j))) := by
    rw [node_ratio_formula]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_zpow, ofMul_pow]
    module
  rw [key, hτ]
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (j - 1)
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self ℓ
  have e1 : (z ^ ℓ / r ^ ℓ) ^ (-((j - 1) * j)) = 1 := by
    have : (j - 1) * j = 2 * t := by
      rw [show j - 1 + 1 = j by ring] at ht; rw [ht]; ring
    rw [this, show -(2 * t) = 2 * (-t) by ring, zpow_mul, zpow_ofNat, hδ, one_zpow]
  have e2 : m ^ (-((ℓ : ℤ) ^ 2 * j)) * m ^ (-(j * ℓ)) = 1 := by
    have hk' : ((ℓ : ℤ)) * (ℓ + 1) = 2 * k := by
      exact_mod_cast (by rw [hk]; ring : ℓ * (ℓ + 1) = 2 * k)
    rw [← zpow_add, show -((ℓ : ℤ) ^ 2 * j) + -(j * ℓ) = 2 * (-(k * j)) by
      linear_combination (-j) * hk', zpow_mul, zpow_ofNat, hm, one_zpow]
  rw [e1, e2, mul_one, mul_one]

variable {F : Type*} [Field F]

/-- Field form of the general identity, with `q = r^(2ℓ)` and the genuine sign `-1`. -/
theorem node_scalar_identity_field (τ z r : F) (hτ0 : τ ≠ 0) (hz : z ≠ 0) (hr : r ≠ 0)
    (ℓ : ℕ) (j : ℤ) (hτ : τ ^ 2 = -1) (hδ : (z ^ ℓ / r ^ ℓ) ^ 2 = 1) :
    (-1 : F) ^ j * (tauAt τ z r ℓ 0 / tauAt τ z r ℓ j) ^ (ℓ : ℤ) =
      (-1 : F) ^ (j * ((ℓ : ℤ) + 1)) * (r ^ (2 * ℓ)) ^ j * z ^ (-((ℓ : ℤ) * j ^ 2)) := by
  have h := congrArg Units.val (node_scalar_identity_general (Units.mk0 τ hτ0) (Units.mk0 z hz)
    (Units.mk0 r hr) (-1) ℓ j (Units.ext (by simpa using hτ)) (by simp)
    (Units.ext (by simpa using hδ)))
  simpa [tauAt, nodeX, Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val] using h

/-- **Node scalar identity (odd `ℓ`)**: `(-1)^j (tauAt 0 / tauAt j)^ℓ = q^j z^(-ℓ j²)` with
`q = r^(2ℓ)`; the residual factor `q^j` is retained. -/
theorem node_scalar_identity (τ z r q : F) (hτ0 : τ ≠ 0) (hz : z ≠ 0) (hr : r ≠ 0)
    (ℓ : ℕ) (hℓ : Odd ℓ) (j : ℤ) (hτ : τ ^ 2 = -1) (hq : r ^ (2 * ℓ) = q)
    (hδ : (z ^ ℓ / r ^ ℓ) ^ 2 = 1) :
    (-1 : F) ^ j * (tauAt τ z r ℓ 0 / tauAt τ z r ℓ j) ^ (ℓ : ℤ) = q ^ j * z ^ (-((ℓ : ℤ) * j ^ 2)) := by
  rw [node_scalar_identity_field τ z r hτ0 hz hr ℓ j hτ hδ, hq]
  obtain ⟨k, rfl⟩ := hℓ
  have : j * (((2 * k + 1 : ℕ) : ℤ) + 1) = 2 * (j * (k + 1)) := by push_cast; ring
  rw [this, zpow_mul]
  norm_num

/-- **Counterexample for even `ℓ`, odd `j`** (characteristic `≠ 2`): the two sides differ by
the sign `-1`, so the identity is false without the parity hypothesis. -/
theorem node_scalar_identity_fails_even (τ z r q : F) (hτ0 : τ ≠ 0) (hz : z ≠ 0) (hr : r ≠ 0)
    (h2 : (2 : F) ≠ 0) (ℓ : ℕ) (hℓ : Even ℓ) (j : ℤ) (hj : Odd j) (hτ : τ ^ 2 = -1)
    (hq : r ^ (2 * ℓ) = q) (hδ : (z ^ ℓ / r ^ ℓ) ^ 2 = 1) :
    (-1 : F) ^ j * (tauAt τ z r ℓ 0 / tauAt τ z r ℓ j) ^ (ℓ : ℤ) =
        -(q ^ j * z ^ (-((ℓ : ℤ) * j ^ 2))) ∧
      (-1 : F) ^ j * (tauAt τ z r ℓ 0 / tauAt τ z r ℓ j) ^ (ℓ : ℤ) ≠
        q ^ j * z ^ (-((ℓ : ℤ) * j ^ 2)) := by
  have hsign : (-1 : F) ^ (j * ((ℓ : ℤ) + 1)) = -1 := by
    have : Odd (j * ((ℓ : ℤ) + 1)) := hj.mul (by exact_mod_cast hℓ.add_one)
    exact this.neg_one_zpow
  have hval : (-1 : F) ^ j * (tauAt τ z r ℓ 0 / tauAt τ z r ℓ j) ^ (ℓ : ℤ) =
      -(q ^ j * z ^ (-((ℓ : ℤ) * j ^ 2))) := by
    rw [node_scalar_identity_field τ z r hτ0 hz hr ℓ j hτ hδ, hq, hsign]; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hq0 : q ≠ 0 := by rw [← hq]; exact pow_ne_zero _ hr
  have hne : q ^ j * z ^ (-((ℓ : ℤ) * j ^ 2)) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hz)
  intro h
  apply hne
  have : (2 : F) * (q ^ j * z ^ (-((ℓ : ℤ) * j ^ 2))) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left h2

end NodeScalar

end GateAKernels.Global
