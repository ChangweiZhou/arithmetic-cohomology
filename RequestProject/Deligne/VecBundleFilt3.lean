import RequestProject.Deligne.VecBundleSESData
import RequestProject.Deligne.VecBundleFilt

/-!
# Compatible models for three-step filtrations of bundles (the `3 × 3` horseshoe) (§9 inputs, F1c)

* **`Filt3Compat S12 S23 S13 SF`**: chartwise compatibility of `E₁ ⊂ E₂ ⊂ E₃` (`S12`, `S23`),
  `E₁ ⊂ E₃ ↠ F` (`S13`) and `L₂ ⊂ F ↠ L₃` (`SF`): `E₁ → E₃` is `E₁ → E₂ → E₃`, `E₃ → L₃` is
  `E₃ → F → L₃`, and `E₂ → E₃ → F` is `E₂ → L₂ → F`, on `U₀`, `U₁`, `U₀₁`.
* `Filt3Compat.dataF`: lift data of the horseshoe of `S23` over `(σ12, n3)` pushed to `F`
  (`ℓ ↦ π₁₃ ∘ ℓ`, `h ↦ π(σ12) ∘ h`, `k ↦ π₁₂ ∘ k`) are lift data of `SF` over `(n2, n3)`.
* **`ModelFilt3.ofData hc σ12 hd`**: the model of `E₃` is the horseshoe `(m1 ⊕ n2) ⊕ n3` of `S23`
  on the data `hd`, `σF` is the horseshoe `n2 ⊕ n3` of `SF` on `hc.dataF σ12 hd`, and
  `P(E₁) → P(E₃) → P(F)` is `inl ∘ i(σ12)`, `π(σ12) × id`. No five lemma is needed: both
  quasi-isomorphisms are horseshoes (`hs_isQIso`).
* **`ModelFilt3.exists`**: every compatible three-step filtration has a `ModelFilt3` over any
  models `m1`, `n2`, `n3`.

General: any commutative ring, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.RRBunModel

variable {R : Type u} [CommRing R] {E1 E2 E3 L2 L3 F : RRBunModel R}

/-- **Chartwise compatibility of a three-step filtration** `E₁ ⊂ E₂ ⊂ E₃`, `F = E₃/E₁`,
`0 → L₂ → F → L₃ → 0`. -/
structure Filt3Compat (S12 : SES E1 E2 L2) (S23 : SES E2 E3 L3) (S13 : SES E1 E3 F)
    (SF : SES L2 F L3) : Prop where
  i0 : S13.i0 = S23.i0 ∘ₗ S12.i0
  i1 : S13.i1 = S23.i1 ∘ₗ S12.i1
  i01 : S13.i01 = S23.i01 ∘ₗ S12.i01
  p0 : S23.p0 = SF.p0 ∘ₗ S13.p0
  p1 : S23.p1 = SF.p1 ∘ₗ S13.p1
  p01 : S23.p01 = SF.p01 ∘ₗ S13.p01
  c0 : S13.p0 ∘ₗ S23.i0 = SF.i0 ∘ₗ S12.p0
  c1 : S13.p1 ∘ₗ S23.i1 = SF.i1 ∘ₗ S12.p1
  c01 : S13.p01 ∘ₗ S23.i01 = SF.i01 ∘ₗ S12.p01

variable {S12 : SES E1 E2 L2} {S23 : SES E2 E3 L3} {S13 : SES E1 E3 F} {SF : SES L2 F L3}

namespace Filt3Compat

variable (hc : Filt3Compat S12 S23 S13 SF)
include hc

lemma ci0 : S13.cech.i0 = S23.cech.i0 ∘ₗ S12.cech.i0 :=
  LinearMap.ext fun x => by simp [SES.cech, hc.i0, hc.i1]

lemma cp0 : S23.cech.π0 = SF.cech.π0 ∘ₗ S13.cech.π0 :=
  LinearMap.ext fun x => by simp [SES.cech, hc.p0, hc.p1]

lemma cc0 : S13.cech.π0 ∘ₗ S23.cech.i0 = SF.cech.i0 ∘ₗ S12.cech.π0 :=
  LinearMap.ext fun x => by
    have e0 := LinearMap.congr_fun hc.c0 x.1
    have e1 := LinearMap.congr_fun hc.c1 x.2
    simp only [LinearMap.comp_apply] at e0 e1
    simp [SES.cech, e0, e1]

/-- **The lift data of `S23` over `(σ12, n3)`, pushed to `F`**, are lift data of `SF`. -/
def dataF {m1 : E1.Model} {n2 : L2.Model} {n3 : L3.Model} (σ12 : S12.Model m1 n2)
    (hd : S23.HsData σ12.toModel n3) : SF.HsData n2 n3 where
  ℓ0 := S13.cech.π0 ∘ₗ hd.ℓ0
  ℓ1 := S13.cech.π1 ∘ₗ hd.ℓ1
  h := σ12.S.π1 ∘ₗ hd.h
  k := S12.cech.π0 ∘ₗ hd.k
  hℓ0 := by rw [← LinearMap.comp_assoc, ← hc.cp0, hd.hℓ0]
  hℓ1 := by rw [← LinearMap.comp_assoc]; exact (congrArg (· ∘ₗ hd.ℓ1) hc.p01).symm.trans hd.hℓ1
  hκ b := by
    have e1 := LinearMap.congr_fun σ12.cu1' (hd.h b)
    have e2 := LinearMap.congr_fun S12.cech.cπ (hd.k b)
    have e3 := LinearMap.congr_fun hc.c01 (σ12.u1 (hd.h b) - cech2 E2.r0 E2.r1 (hd.k b))
    have e4 := LinearMap.congr_fun S13.cech.cπ (hd.ℓ0 b)
    have e5 := hd.hκ b
    simp only [LinearMap.comp_apply] at e1 e2 e3 e4 ⊢
    change SF.cech.i1 (n2.u1 (σ12.S.π1 (hd.h b)) - cech2 L2.r0 L2.r1 (S12.cech.π0 (hd.k b))) =
      cech2 F.r0 F.r1 (S13.cech.π0 (hd.ℓ0 b)) - S13.cech.π1 (hd.ℓ1 (n3.dP b))
    rw [← e1, e2, ← map_sub]
    change SF.i01 (S12.p01 _) = _
    rw [← e3]
    change S13.cech.π1 (S23.cech.i1 (σ12.toModel.u1 (hd.h b) - _)) = _
    rw [e5, map_sub, e4]

end Filt3Compat

variable {m1 : E1.Model} {n2 : L2.Model} {n3 : L3.Model}

/-- **The `3 × 3` horseshoe**: a `ModelFilt3` from a model `σ12` of `E₁ ⊂ E₂` and lift data
`hd` of `S23` over `(σ12, n3)`. -/
def ModelFilt3.ofData (hc : Filt3Compat S12 S23 S13 SF) (σ12 : S12.Model m1 n2)
    (hd : S23.HsData σ12.toModel n3) : ModelFilt3 S12 S23 S13 SF m1 n2 n3 where
  σ12 := σ12
  σF := SES.Model.ofData (hc.dataF σ12 hd)
  P0 := (SES.Model.ofData hd).P0
  P1 := (SES.Model.ofData hd).P1
  dP := (SES.Model.ofData hd).dP
  u0 := (SES.Model.ofData hd).u0
  u1 := (SES.Model.ofData hd).u1
  model := (SES.Model.ofData hd).model
  hP0 := (SES.Model.ofData hd).hP0
  hP1 := (SES.Model.ofData hd).hP1
  BD := (SES.Model.ofData hd).S
  AD :=
    { i0 := LinearMap.inl R _ _ ∘ₗ σ12.S.i0
      π0 := σ12.S.π0.prodMap LinearMap.id
      i1 := LinearMap.inl R _ _ ∘ₗ σ12.S.i1
      π1 := σ12.S.π1.prodMap LinearMap.id
      h0 := σ12.S.h0.inl_comp_prodMap
      h1 := σ12.S.h1.inl_comp_prodMap
      ci := LinearMap.ext fun a => by
        have e := LinearMap.congr_fun σ12.S.ci a
        simp only [LinearMap.comp_apply] at e
        change hsD σ12.dP n3.dP hd.h (σ12.S.i0 a, 0) = (σ12.S.i1 (m1.dP a), 0)
        simp [e]
      cπ := LinearMap.ext fun x => by
        have e := LinearMap.congr_fun σ12.S.cπ x.1
        simp only [LinearMap.comp_apply] at e
        change hsD n2.dP n3.dP (σ12.S.π1 ∘ₗ hd.h) (σ12.S.π0 x.1, x.2) =
          (σ12.S.π1 (hsD σ12.dP n3.dP hd.h x).1, (hsD σ12.dP n3.dP hd.h x).2)
        simp [e] }
  i0 := rfl
  i1 := rfl
  p0 := rfl
  p1 := rfl
  c0 := LinearMap.ext fun x => by simp [SES.Model.ofData]
  c1 := LinearMap.ext fun x => by simp [SES.Model.ofData]
  bu0 := (SES.Model.ofData hd).cu0
  bu0' := (SES.Model.ofData hd).cu0'
  bu1 := (SES.Model.ofData hd).cu1
  bu1' := (SES.Model.ofData hd).cu1'
  au0 := LinearMap.ext fun a => by
    have e := LinearMap.congr_fun σ12.cu0 a
    have e' := LinearMap.congr_fun hc.ci0 (m1.u0 a)
    simp only [LinearMap.comp_apply] at e e' ⊢
    change hsU0 S23.cech.i0 σ12.u0 hd.k hd.ℓ0 (σ12.S.i0 a, 0) = _
    simp [e, e']
  au0' := LinearMap.ext fun x => by
    have e := LinearMap.congr_fun σ12.cu0' x.1
    have e' := fun z => LinearMap.congr_fun hc.cc0 z
    simp only [LinearMap.comp_apply] at e e' ⊢
    change S13.cech.π0 (hsU0 S23.cech.i0 σ12.u0 hd.k hd.ℓ0 x) =
      hsU0 SF.cech.i0 n2.u0 (S12.cech.π0 ∘ₗ hd.k) (S13.cech.π0 ∘ₗ hd.ℓ0) (σ12.S.π0 x.1, x.2)
    simp [map_add, e', e]
  au1 := LinearMap.ext fun a => by
    have e := LinearMap.congr_fun σ12.cu1 a
    have e' := LinearMap.congr_fun hc.i01 (m1.u1 a)
    simp only [LinearMap.comp_apply] at e e' ⊢
    change hsU1 S23.cech.i1 σ12.u1 hd.ℓ1 (σ12.S.i1 a, 0) = _
    simp only [hsU1_apply, map_zero, add_zero, e]
    exact e'.symm
  au1' := LinearMap.ext fun y => by
    have e := LinearMap.congr_fun σ12.cu1' y.1
    have e' := LinearMap.congr_fun hc.c01 (σ12.u1 y.1)
    simp only [LinearMap.comp_apply] at e e' ⊢
    change S13.cech.π1 (hsU1 S23.cech.i1 σ12.u1 hd.ℓ1 y) =
      hsU1 SF.cech.i1 n2.u1 (S13.cech.π1 ∘ₗ hd.ℓ1) (σ12.S.π1 y.1, y.2)
    simp only [hsU1_apply, map_add, LinearMap.comp_apply]
    change S13.p01 (S23.i01 _) + _ = SF.i01 _ + _
    rw [e', ← e]
    rfl

/-- **Every compatible three-step filtration of bundles has compatible models** over any
models of `E₁`, `L₂`, `L₃` (the `3 × 3` horseshoe). -/
theorem ModelFilt3.exists (hc : Filt3Compat S12 S23 S13 SF) (m1 : E1.Model) (n2 : L2.Model)
    (n3 : L3.Model) : Nonempty (ModelFilt3 S12 S23 S13 SF m1 n2 n3) := by
  obtain ⟨σ12⟩ := S12.exists_model m1 n2
  obtain ⟨hd⟩ := SES.HsData.exists S23 σ12.toModel n3
  exact ⟨ModelFilt3.ofData hc σ12 hd⟩

end ArithCoh.Deligne.RR.RRBunModel
