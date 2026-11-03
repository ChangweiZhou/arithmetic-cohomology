import RequestProject.Mumford.UniversalWeierstrass.AdjunctionQY
import RequestProject.Mumford.UniversalWeierstrass.DRRPoint

/-!
# `⟨𝒪(Q), M⟩` for a smooth affine section `Q = (x₀, y₀)` and its adjunction trivialization

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §36 and the committed receipt.

The general-`y₀` version of the first half of `DRRPoint.lean`, in the namespace `PtY`, with
`u = 2y₀ + a₁x₀ + a₃` a unit.
* `pairQ = N_Q(M|_Q)` with `M|_{D₊Z} = m_Q ⊗ ω_Z⁻¹`. `pairQ_generator`: it is free of rank one.
* `valueQ_adj`: `valueQ` is the pairing through the adjunction `adjQ`.
* `φQ` is the induced functional, and `kToDual_one`: `1 ↦ φQ` generates `pairQ^∨`.
-/

open Polynomial Module TensorProduct PiTensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace ArithCoh.UniversalWeierstrass.PtY

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)
  (x₀ y₀ : k) (hQ : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
  (hu : IsUnit (2 * y₀ + W.a₁ * x₀ + W.a₃))

/-! ### The divisor `Q` -/

/-- Evaluation at `Q` as a `k`-algebra map. -/
def evQAlg : ZRing W →ₐ[k] k :=
  { evQ W x₀ y₀ hQ with commutes' := evQ_algebraMap W x₀ y₀ hQ }

lemma evQAlg_surjective : Function.Surjective (evQAlg W x₀ y₀ hQ) :=
  fun c => ⟨algebraMap k _ c, evQ_algebraMap W x₀ y₀ hQ c⟩

/-- `O_Q ≅ k`. -/
lemma mQ_eq_ker : mQ W x₀ y₀ hQ = RingHom.ker (evQAlg W x₀ y₀ hQ) := by
  ext f; exact Iff.rfl

/-- `O_Q ≅ k`. -/
def oQEquiv : RQZ W x₀ y₀ hQ ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k (mQ_eq_ker W x₀ y₀ hQ)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evQAlg_surjective W x₀ y₀ hQ))

lemma oQEquiv_mk (f : ZRing W) : oQEquiv W x₀ y₀ hQ (Ideal.Quotient.mk _ f) = evQ W x₀ y₀ hQ f := rfl

/-- **The divisor `Q`**, of degree one. -/
abbrev Qdiv : FiniteDivisor (k := k) (ZRing W) where
  J := mQ W x₀ y₀ hQ
  d := 1
  basis := (Basis.singleton (Fin 1) k).map (oQEquiv W x₀ y₀ hQ).toLinearEquiv.symm

/-- `M = L ⊗ ω⁻¹` on `D₊Z`: `L|_{D₊Z} = m_Q`. -/
abbrev MZ := (mQ W x₀ y₀ hQ) ⊗[ZRing W] ωZinv W

/-- **`⟨𝒪(Q), M⟩ = N_Q(M|_Q)`.** -/
abbrev pairQ := pairing (Qdiv W x₀ y₀ hQ) (MZ W x₀ y₀ hQ)

/-! ### The adjunction pairing `ψ_Q ⊗ ω⁻¹|_Q → O_Q` -/

/-- `u = 2y₀ + a₁x₀ + a₃`. -/
abbrev uQ : k := 2 * y₀ + W.a₁ * x₀ + W.a₃

lemma mk_cZ_evQ (r : ZRing W) :
    Ideal.Quotient.mk (mQ W x₀ y₀ hQ) (cZ W (evQ W x₀ y₀ hQ r)) = Ideal.Quotient.mk _ r := by
  rw [Ideal.Quotient.eq]
  have := sub_ev_mem W x₀ y₀ hQ r
  rw [← neg_mem_iff, neg_sub]; exact this

lemma ψcoordQ_smul (r : ZRing W) (w : ψQ W x₀ y₀ hQ) :
    ψcoordQ W x₀ y₀ hQ hu (r • w) = evQ W x₀ y₀ hQ r * ψcoordQ W x₀ y₀ hQ hu w := by
  obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective _ w
  rw [← map_smul, ψcoordQ_mk, ψcoordQ_mk, Submodule.coe_smul, smul_eq_mul, map_mul,
    DualNumber.snd_mul, fst_tanQ, fst_tanQ, show evQ W x₀ y₀ hQ (g : ZRing W) = 0 from g.2]
  ring

lemma toDual_add (ψ ψ' : ωZinv W) :
    ωZinv.toDual W (ψ + ψ') = ωZinv.toDual W ψ + ωZinv.toDual W ψ' := rfl

lemma toDual_smul (r : ZRing W) (ψ : ωZinv W) :
    ωZinv.toDual W (r • ψ) = r • ωZinv.toDual W ψ := rfl

/-- The pairing on generators: `(h, ψ) ↦ ψcoord[h] · u · ψ(η_Z)` in `O_Q`. -/
def valueB : (mQ W x₀ y₀ hQ) →ₗ[ZRing W] ωZinv W →ₗ[ZRing W] RQZ W x₀ y₀ hQ :=
  LinearMap.mk₂ (ZRing W) (fun h ψ =>
      Ideal.Quotient.mk _ (cZ W (ψcoordQ W x₀ y₀ hQ hu ((mQ W x₀ y₀ hQ).toCotangent h) * uQ W x₀ y₀)) *
        Ideal.Quotient.mk _ (ωZinv.toDual W ψ (ηZ W)))
    (fun h h' ψ => by beta_reduce; simp only [map_add, add_mul])
    (fun r h ψ => by
      beta_reduce
      rw [map_smul, ψcoordQ_smul, mul_assoc, cZ, map_mul, map_mul, ← cZ, mk_cZ_evQ, mul_assoc,
        Algebra.smul_def, Ideal.Quotient.algebraMap_eq])
    (fun h ψ ψ' => by beta_reduce; rw [toDual_add, LinearMap.add_apply, map_add, mul_add])
    (fun r h ψ => by
      beta_reduce
      rw [toDual_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq]; ring)

/-- `M|_{D₊Z} → O_Q`. -/
def valueZ : MZ W x₀ y₀ hQ →ₗ[ZRing W] RQZ W x₀ y₀ hQ := TensorProduct.lift (valueB W x₀ y₀ hQ hu)

/-- **The adjunction pairing** `O_Q ⊗ M → O_Q`. -/
def valueQ : RQZ W x₀ y₀ hQ ⊗[ZRing W] MZ W x₀ y₀ hQ →ₗ[RQZ W x₀ y₀ hQ] RQZ W x₀ y₀ hQ :=
  LinearMap.liftBaseChange (RQZ W x₀ y₀ hQ) (valueZ W x₀ y₀ hQ hu)

lemma valueQ_tmul (h : mQ W x₀ y₀ hQ) (ψ : ωZinv W) :
    valueQ W x₀ y₀ hQ hu ((1 : RQZ W x₀ y₀ hQ) ⊗ₜ (h ⊗ₜ ψ)) =
      Ideal.Quotient.mk _ (cZ W (ψcoordQ W x₀ y₀ hQ hu ((mQ W x₀ y₀ hQ).toCotangent h) * uQ W x₀ y₀)) *
        Ideal.Quotient.mk _ (ωZinv.toDual W ψ (ηZ W)) := by
  rw [valueQ, LinearMap.liftBaseChange_tmul, one_smul, valueZ, TensorProduct.lift.tmul]; rfl

/-- The local generator `1 ⊗ ((x − x₀) ⊗ (1_1 ⊗ η^∨))` of `O_Q ⊗ M`. -/
def gQ0 : RQZ W x₀ y₀ hQ ⊗[ZRing W] MZ W x₀ y₀ hQ :=
  (1 : RQZ W x₀ y₀ hQ) ⊗ₜ ((⟨_, xsub_mem W x₀ y₀ hQ⟩ : mQ W x₀ y₀ hQ) ⊗ₜ τM W 1)

lemma τM_one_ηZ : ωZinv.toDual W (τM W 1) (ηZ W) = -1 := by
  have h := τM_one_eta W
  rw [map_neg] at h
  linear_combination -h

lemma valueQ_gQ0 : valueQ W x₀ y₀ hQ hu (gQ0 W x₀ y₀ hQ) = -Ideal.Quotient.mk _ (cZ W (uQ W x₀ y₀)) := by
  rw [gQ0, valueQ_tmul, show (mQ W x₀ y₀ hQ).toCotangent ⟨_, xsub_mem W x₀ y₀ hQ⟩ = xCot W x₀ y₀ hQ from rfl,
    ψcoordQ_xCot, one_mul, τM_one_ηZ, map_neg, map_one, mul_neg, mul_one]

lemma valueQ_gQ0_isUnit : IsUnit (valueQ W x₀ y₀ hQ hu (gQ0 W x₀ y₀ hQ)) := by
  rw [valueQ_gQ0]
  exact ((hu.map (algebraMap k (ZRing W))).map (Ideal.Quotient.mk (mQ W x₀ y₀ hQ))).neg

/-! ### `O_Q ⊗ M` is free of rank one on `gQ0` -/

lemma tmul_sq_zero (ψ : ωZinv W) (z : ZRing W) (hz2 : z ∈ mQ W x₀ y₀ hQ ^ 2)
    (hz : z ∈ mQ W x₀ y₀ hQ) :
    (1 : RQZ W x₀ y₀ hQ) ⊗ₜ[ZRing W] ((⟨z, hz⟩ : mQ W x₀ y₀ hQ) ⊗ₜ[ZRing W] ψ) = 0 := by
  rw [pow_two] at hz2
  have key : ∀ z (hz2 : z ∈ mQ W x₀ y₀ hQ * mQ W x₀ y₀ hQ),
      (1 : RQZ W x₀ y₀ hQ) ⊗ₜ[ZRing W] ((⟨z, Ideal.mul_le_left hz2⟩ : mQ W x₀ y₀ hQ) ⊗ₜ[ZRing W] ψ) = 0 := by
    intro z hz2
    induction hz2 using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have : (⟨a * b, Ideal.mul_le_left (Ideal.mul_mem_mul ha hb)⟩ : mQ W x₀ y₀ hQ) =
          a • (⟨b, hb⟩ : mQ W x₀ y₀ hQ) := rfl
      rw [this, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        ← algebraMap_smul (RQZ W x₀ y₀ hQ) a, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
    | add x hx y hy ihx ihy =>
      have : (⟨x + y, Ideal.mul_le_left (add_mem hx hy)⟩ : mQ W x₀ y₀ hQ) =
          ⟨x, Ideal.mul_le_left hx⟩ + ⟨y, Ideal.mul_le_left hy⟩ := rfl
      rw [this, TensorProduct.add_tmul, TensorProduct.tmul_add, ihx, ihy, add_zero]
  exact key z hz2

include hu in
/-- **Every element of `O_Q ⊗ M` is a multiple of `gQ0`.** -/
theorem eq_smul_gQ0 (t : RQZ W x₀ y₀ hQ ⊗[ZRing W] MZ W x₀ y₀ hQ) :
    ∃ r : RQZ W x₀ y₀ hQ, t = r • gQ0 W x₀ y₀ hQ := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y hx hy =>
    obtain ⟨r, rfl⟩ := hx; obtain ⟨r', rfl⟩ := hy; exact ⟨r + r', (add_smul _ _ _).symm⟩
  | tmul a m =>
    suffices H : ∀ m : MZ W x₀ y₀ hQ, ∃ r, (1 : RQZ W x₀ y₀ hQ) ⊗ₜ[ZRing W] m = r • gQ0 W x₀ y₀ hQ by
      obtain ⟨r, hr⟩ := H m
      refine ⟨a * r, ?_⟩
      rw [mul_smul, ← hr, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    intro m
    induction m using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [TensorProduct.tmul_zero, zero_smul]⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx; obtain ⟨r', hr'⟩ := hy
      exact ⟨r + r', by rw [TensorProduct.tmul_add, hr, hr', add_smul]⟩
    | tmul h ψ =>
      have hψ : ψ = (τM W).symm ψ • τM W 1 := by
        rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
      set f := (τM W).symm ψ
      have hc := ψQ_eq_smul W x₀ y₀ hQ hu ((mQ W x₀ y₀ hQ).toCotangent h)
      set c := ψcoordQ W x₀ y₀ hQ hu ((mQ W x₀ y₀ hQ).toCotangent h)
      rw [xCot, ← map_smul, Ideal.toCotangent_eq] at hc
      have hsplit : h = cZ W c • (⟨_, xsub_mem W x₀ y₀ hQ⟩ : mQ W x₀ y₀ hQ) +
          ⟨(h : ZRing W) - cZ W c * (xZ W - cZ W x₀),
            sub_mem h.2 (Ideal.mul_mem_left _ _ (xsub_mem W x₀ y₀ hQ))⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
        ring
      refine ⟨Ideal.Quotient.mk _ (f * cZ W c), ?_⟩
      have e1 : (1 : RQZ W x₀ y₀ hQ) ⊗ₜ[ZRing W] (h ⊗ₜ[ZRing W] ψ) =
          f • ((1 : RQZ W x₀ y₀ hQ) ⊗ₜ[ZRing W] (h ⊗ₜ[ZRing W] τM W 1)) := by
        conv_lhs => rw [hψ]
        rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      have e2 : (1 : RQZ W x₀ y₀ hQ) ⊗ₜ[ZRing W] (h ⊗ₜ[ZRing W] τM W 1) = cZ W c • gQ0 W x₀ y₀ hQ := by
        conv_lhs => rw [hsplit]
        have hc' : (h : ZRing W) - cZ W c * (xZ W - cZ W x₀) ∈ mQ W x₀ y₀ hQ ^ 2 := by
          have := hc; simp only [Submodule.coe_smul, smul_eq_mul] at this; exact this
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add,
          tmul_sq_zero W x₀ y₀ hQ (τM W 1) ((h : ZRing W) - cZ W c * (xZ W - cZ W x₀)) hc',
          add_zero, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        rfl
      rw [e1, e2, smul_smul, ← algebraMap_smul (RQZ W x₀ y₀ hQ) (f * cZ W c)]
      rfl

include hu in
/-- `b ↦ b • gQ0` is bijective. -/
theorem mulBy_gQ0_bijective :
    Function.Bijective (mulBy (k := k) (B := RQZ W x₀ y₀ hQ) (gQ0 W x₀ y₀ hQ)) := by
  constructor
  · intro a b hab
    simp only [mulBy_apply] at hab
    have := congrArg (valueQ W x₀ y₀ hQ hu) hab
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact (valueQ_gQ0_isUnit W x₀ y₀ hQ hu).mul_right_cancel this
  · intro t
    obtain ⟨r, rfl⟩ := eq_smul_gQ0 W x₀ y₀ hQ hu t
    exact ⟨r, by rw [mulBy_apply]⟩

/-! ### `valueQ` is the adjunction pairing -/

/-- `ψ ∈ ω⁻¹` as a functional `O_Q ⊗ ω → O_Q`. -/
def ψbar (ψ : ωZinv W) : RQZ W x₀ y₀ hQ ⊗[ZRing W] cotangentDetLine (PZ W) →ₗ[RQZ W x₀ y₀ hQ] RQZ W x₀ y₀ hQ :=
  LinearMap.liftBaseChange (RQZ W x₀ y₀ hQ)
    ((Ideal.Quotient.mkₐ (ZRing W) (mQ W x₀ y₀ hQ)).toLinearMap ∘ₗ ωZinv.toDual W ψ)

lemma ψbar_tmul (ψ : ωZinv W) (a : RQZ W x₀ y₀ hQ) (v : cotangentDetLine (PZ W)) :
    ψbar W x₀ y₀ hQ ψ (a ⊗ₜ v) = a * Ideal.Quotient.mk _ (ωZinv.toDual W ψ v) := by
  rw [ψbar, LinearMap.liftBaseChange_tmul, smul_eq_mul]; rfl

lemma ψcoordQ_smulQ (r : RQZ W x₀ y₀ hQ) (w : ψQ W x₀ y₀ hQ) :
    ψcoordQ W x₀ y₀ hQ hu (r • w) = oQEquiv W x₀ y₀ hQ r * ψcoordQ W x₀ y₀ hQ hu w := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [show Ideal.Quotient.mk (mQ W x₀ y₀ hQ) t • w = t • w from algebraMap_smul (RQZ W x₀ y₀ hQ) t w,
    ψcoordQ_smul, oQEquiv_mk]

lemma ω_eq_smul (w : RQZ W x₀ y₀ hQ ⊗[ZRing W] cotangentDetLine (PZ W)) :
    ∃ r : RQZ W x₀ y₀ hQ, w = r • ((1 : RQZ W x₀ y₀ hQ) ⊗ₜ ηZ W) := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y hx hy =>
    obtain ⟨r, rfl⟩ := hx; obtain ⟨r', rfl⟩ := hy; exact ⟨r + r', (add_smul _ _ _).symm⟩
  | tmul a v =>
    have hv : v = (genBasis (ebZ W) (fbZ W)).repr v 0 • ηZ W := by
      conv_lhs => rw [← (genBasis (ebZ W) (fbZ W)).sum_repr v]
      rw [Fin.sum_univ_one, ηZ_basis]
    refine ⟨a * Ideal.Quotient.mk _ ((genBasis (ebZ W) (fbZ W)).repr v 0), ?_⟩
    conv_lhs => rw [hv]
    rw [TensorProduct.tmul_smul, ← algebraMap_smul (RQZ W x₀ y₀ hQ), Ideal.Quotient.algebraMap_eq,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm]

/-- **`valueQ` is the pairing through adjunction**: for every `h ∈ m_Q`, every `ψ`, and every
`w ∈ O_Q ⊗ ω` with `adjQ w = [h]`, `valueQ(1 ⊗ (h ⊗ ψ)) = ψ(w)`. -/
theorem valueQ_adj (h : mQ W x₀ y₀ hQ) (ψ : ωZinv W)
    (w : RQZ W x₀ y₀ hQ ⊗[ZRing W] cotangentDetLine (PZ W))
    (hw : adjQ W x₀ y₀ hQ hu w = (mQ W x₀ y₀ hQ).toCotangent h) :
    valueQ W x₀ y₀ hQ hu ((1 : RQZ W x₀ y₀ hQ) ⊗ₜ (h ⊗ₜ ψ)) = ψbar W x₀ y₀ hQ ψ w := by
  obtain ⟨r, rfl⟩ := ω_eq_smul W x₀ y₀ hQ w
  rw [map_smul, adjQ_ηZ, smul_smul] at hw
  have hc := congrArg (ψcoordQ W x₀ y₀ hQ hu) hw
  rw [ψcoordQ_smulQ, ψcoordQ_xCot, mul_one] at hc
  have hinv : oQEquiv W x₀ y₀ hQ (-(((cQ_isUnit W x₀ y₀ hQ hu).unit⁻¹ : (RQZ W x₀ y₀ hQ)ˣ) : RQZ W x₀ y₀ hQ)) *
      uQ W x₀ y₀ = 1 := by
    have h1 : oQEquiv W x₀ y₀ hQ (cQ W x₀ y₀ hQ) = -uQ W x₀ y₀ := by
      rw [cQ_eq, map_neg, oQEquiv_mk, evQ_algebraMap]
    have h2 : oQEquiv W x₀ y₀ hQ (((cQ_isUnit W x₀ y₀ hQ hu).unit⁻¹ : (RQZ W x₀ y₀ hQ)ˣ) : RQZ W x₀ y₀ hQ) *
        oQEquiv W x₀ y₀ hQ (cQ W x₀ y₀ hQ) = 1 := by
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
    rw [h1] at h2
    rw [map_neg]; linear_combination h2
  have hr : oQEquiv W x₀ y₀ hQ r = ψcoordQ W x₀ y₀ hQ hu ((mQ W x₀ y₀ hQ).toCotangent h) * uQ W x₀ y₀ := by
    rw [map_mul] at hc
    linear_combination (uQ W x₀ y₀) * hc - oQEquiv W x₀ y₀ hQ r * hinv
  have hr' : r = Ideal.Quotient.mk _ (cZ W (ψcoordQ W x₀ y₀ hQ hu ((mQ W x₀ y₀ hQ).toCotangent h) *
      uQ W x₀ y₀)) := (oQEquiv W x₀ y₀ hQ).injective (by rw [hr, oQEquiv_mk, evQ_algebraMap])
  rw [valueQ_tmul, map_smul, ψbar_tmul, one_mul, smul_eq_mul, hr']

/-! ### `⟨𝒪(Q), M⟩` and its canonical functional -/

/-- The local generator `(x − x₀) ⊗ (1_1 ⊗ η^∨)` of `M` at `Q`. -/
def mQ0 : MZ W x₀ y₀ hQ := (⟨_, xsub_mem W x₀ y₀ hQ⟩ : mQ W x₀ y₀ hQ) ⊗ₜ τM W 1

include hu in
/-- **`⟨𝒪(Q), M⟩` is free of rank one** on `N_Q(mQ0)`. -/
theorem pairQ_generator (f : pairQ W x₀ y₀ hQ) :
    ∃! c : k, f = c • pairingOf (Qdiv W x₀ y₀ hQ) (mQ0 W x₀ y₀ hQ) :=
  normOf_generator (Qdiv W x₀ y₀ hQ).basis _ (mulBy_gQ0_bijective W x₀ y₀ hQ hu) f

/-- The basis `N_Q(mQ0)`. -/
def pQBasis : Basis Unit k (pairQ W x₀ y₀ hQ) :=
  basisOfUnique (pairingOf (Qdiv W x₀ y₀ hQ) (mQ0 W x₀ y₀ hQ)) (pairQ_generator W x₀ y₀ hQ hu)

/-- `valueQ` with values in `k`. -/
def valueK : RQZ W x₀ y₀ hQ ⊗[ZRing W] MZ W x₀ y₀ hQ →ₗ[k] k :=
  (oQEquiv W x₀ y₀ hQ).toLinearMap ∘ₗ (valueQ W x₀ y₀ hQ hu).restrictScalars k

/-- **The canonical functional `φQ : ⟨𝒪(Q), M⟩ → k`**, `N_Q(m) ↦ valueQ(m|_Q)`. -/
def φQ : Module.Dual k (pairQ W x₀ y₀ hQ) where
  toFun N := N (AlternatingMap.ofSubsingleton k _ k (0 : Fin 1) (valueK W x₀ y₀ hQ hu)) (fun _ => 1)
  map_add' N N' := rfl
  map_smul' c N := rfl

theorem φQ_pairingOf (m : MZ W x₀ y₀ hQ) :
    φQ W x₀ y₀ hQ hu (pairingOf (Qdiv W x₀ y₀ hQ) m) = valueK W x₀ y₀ hQ hu ((1 : RQZ W x₀ y₀ hQ) ⊗ₜ m) := by
  show (AlternatingMap.ofSubsingleton k _ k (0 : Fin 1) (valueK W x₀ y₀ hQ hu))
    (fun _ => (1 : RQZ W x₀ y₀ hQ) • ((1 : RQZ W x₀ y₀ hQ) ⊗ₜ m)) = _
  rw [AlternatingMap.ofSubsingleton_apply_apply, one_smul]

lemma φQ_gen : φQ W x₀ y₀ hQ hu (pairingOf (Qdiv W x₀ y₀ hQ) (mQ0 W x₀ y₀ hQ)) = -uQ W x₀ y₀ := by
  rw [φQ_pairingOf, valueK, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    show (1 : RQZ W x₀ y₀ hQ) ⊗ₜ mQ0 W x₀ y₀ hQ = gQ0 W x₀ y₀ hQ from rfl, valueQ_gQ0, AlgEquiv.toLinearMap_apply,
    map_neg, oQEquiv_mk, evQ_algebraMap]

/-- **`k ≃ ⟨𝒪(Q), M⟩^∨`, `1 ↦ φQ`.** -/
def kToDual : k ≃ₗ[k] Module.Dual k (pairQ W x₀ y₀ hQ) :=
  (Basis.singleton Unit k).equiv ((pQBasis W x₀ y₀ hQ hu).dualBasis.unitsSMul fun _ => -hu.unit)
    (Equiv.refl Unit)

lemma kToDual_one : kToDual W x₀ y₀ hQ hu 1 = φQ W x₀ y₀ hQ hu := by
  apply (pQBasis W x₀ y₀ hQ hu).ext
  intro i
  rw [show (1 : k) = Basis.singleton Unit k () from by simp, kToDual, Basis.equiv_apply,
    Equiv.refl_apply, Basis.unitsSMul_apply, LinearMap.smul_apply, Basis.dualBasis_apply_self,
    if_pos rfl, Units.smul_def, smul_eq_mul, mul_one, Units.val_neg, IsUnit.unit_spec,
    show pQBasis W x₀ y₀ hQ hu i = pairingOf (Qdiv W x₀ y₀ hQ) (mQ0 W x₀ y₀ hQ) from basisOfUnique_apply _ _ i,
    φQ_gen]

end ArithCoh.UniversalWeierstrass.PtY
