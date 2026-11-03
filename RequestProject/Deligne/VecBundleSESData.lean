import RequestProject.Deligne.VecBundleAdd
import RequestProject.Deligne.VecBundleHorseshoeQIso

/-!
# Models of a short exact sequence of bundles from explicit lift data (§9 inputs, F1b)

* **`SES.Model.ofData SE m' m'' hd`**: for lift data `hd : SE.HsData m' m''`
  (`ℓ₀, ℓ₁, h, k` with `π ∘ ℓ = u''` and the defect identity), the horseshoe model
  `P' ⊕ P''` of `SE` (`hs_isQIso`), with the split sequence `inl`/`snd`.
  Lift data always exist (`SES.HsData.exists`, from `exists_hs_data`); this repackages
  `SES.exists_model` so that the data can be chosen (`VecBundleFilt3`).
* `ShortExact.inl_comp_prodMap`: `0 → A → B × D → C × D → 0` from `0 → A → B → C → 0`.

General: any commutative ring, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

theorem ShortExact.inl_comp_prodMap {R : Type*} [CommRing R] {A B C D : Type*} [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D]
    [Module R D] {i : A →ₗ[R] B} {π : B →ₗ[R] C} (h : ShortExact i π) :
    ShortExact (LinearMap.inl R B D ∘ₗ i) (π.prodMap (LinearMap.id : D →ₗ[R] D)) where
  inj x y hxy := h.inj (congrArg Prod.fst hxy)
  exact y := by
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := (h.exact y.1).mp (congrArg Prod.fst hy)
      exact ⟨a, Prod.ext ha (congrArg Prod.snd hy).symm⟩
    · rintro ⟨x, rfl⟩
      exact Prod.ext (h.exact.apply_apply_eq_zero x) rfl
  surj y := by
    obtain ⟨b, hb⟩ := h.surj y.1
    exact ⟨(b, y.2), Prod.ext hb rfl⟩

namespace RR.RRBunModel

variable {R : Type u} [CommRing R] {E' E E'' : RRBunModel R}

/-- **Lift data for the horseshoe of `SE` over the models `m'`, `m''`.** -/
structure SES.HsData (SE : SES E' E E'') (m' : E'.Model) (m'' : E''.Model) where
  ℓ0 : m''.P0 →ₗ[R] E.E0 × E.E1
  ℓ1 : m''.P1 →ₗ[R] E.E01
  h : m''.P0 →ₗ[R] m'.P1
  k : m''.P0 →ₗ[R] E'.E0 × E'.E1
  hℓ0 : SE.cech.π0 ∘ₗ ℓ0 = m''.u0
  hℓ1 : SE.cech.π1 ∘ₗ ℓ1 = m''.u1
  hκ : ∀ b, SE.cech.i1 (m'.u1 (h b) - cech2 E'.r0 E'.r1 (k b)) =
    cech2 E.r0 E.r1 (ℓ0 b) - ℓ1 (m''.dP b)

/-- Lift data always exist (`exists_hs_data`). -/
theorem SES.HsData.exists (SE : SES E' E E'') (m' : E'.Model) (m'' : E''.Model) :
    Nonempty (SE.HsData m' m'') := by
  obtain ⟨ℓ0, ℓ1, h, k, hℓ0, hℓ1, hκ⟩ :=
    exists_hs_data SE.cech.h0 SE.cech.h1 SE.cech.cπ m'.model m''.model
  exact ⟨⟨ℓ0, ℓ1, h, k, hℓ0, hℓ1, hκ⟩⟩

variable {SE : SES E' E E''} {m' : E'.Model} {m'' : E''.Model}

/-- **The horseshoe model of `SE` on the lift data `hd`**: `P' ⊕ P''` with
`d(a, b) = (d' a + h b, d'' b)`, `u⁰(a, b) = I₀(u'⁰ a + k b) + ℓ₀ b`, `u¹(x, y) = I₁ u'¹ x + ℓ₁ y`. -/
def SES.Model.ofData (hd : SE.HsData m' m'') : SE.Model m' m'' where
  P0 := m'.P0 × m''.P0
  P1 := m'.P1 × m''.P1
  dP := hsD m'.dP m''.dP hd.h
  u0 := hsU0 SE.cech.i0 m'.u0 hd.k hd.ℓ0
  u1 := hsU1 SE.cech.i1 m'.u1 hd.ℓ1
  model := hs_isQIso SE.cech.h0 SE.cech.h1 SE.cech.ci SE.cech.cπ m'.model m''.model hd.hℓ0
    hd.hℓ1 hd.hκ
  hP0 := fun p => by rw [rankAtStalk_prod, Pi.add_apply, m'.hP0 p, m''.hP0 p]
  hP1 := fun p => by rw [rankAtStalk_prod, Pi.add_apply, m'.hP1 p, m''.hP1 p]
  S := { i0 := LinearMap.inl R _ _, π0 := LinearMap.snd R _ _, i1 := LinearMap.inl R _ _,
         π1 := LinearMap.snd R _ _, h0 := splitSE, h1 := splitSE, ci := hsD_inl _,
         cπ := (snd_hsD _).symm }
  cu0 := hsU0_inl _ _
  cu0' := K0_hsU0 SE.cech.h0 hd.hℓ0
  cu1 := hsU1_inl _
  cu1' := K1_hsU1 SE.cech.h1 hd.hℓ1

end RR.RRBunModel

end ArithCoh.Deligne
