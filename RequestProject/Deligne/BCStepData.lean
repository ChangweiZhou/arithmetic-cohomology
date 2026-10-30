import RequestProject.Deligne.BCFp
import RequestProject.Deligne.UniversalModel

/-!
# The data comparing a divisor step with its base change (worker E, MT7c, partial)

**General.** For divisor steps `G : GDiv B' B` over `R` and `GS : GDiv B'_S B_S` over `S` whose
Čech complexes are identified with the base changes (`c₀, c₁, c₀', c₁'`, `hc`, `hc'`), flat
overlap modules, a window `f` of `B'` and compatible `ι` (`hι0`, `hι1`):

* `fS`, `fS_comp`: the base-changed window `c₁' ∘ f_S ∘ piScalarRight⁻¹` on `B'_S`;
* `hF'bc`, `hFbc`: `S ⊗` the fibre-product models are models of `C(B'_S)`, `C(B_S)`
  (`IsQIso.baseChange_of_flat`);
* `e0'`, `e0`, `hfS`: `S ⊗ fpP0 ≃ fpP0_S` for `B'` and `B` (`fpEquivOf`), and the window spans;
* `hi0`, `hπ0`: these isomorphisms are compatible with the sequences `0 → P'_f → P_{ιf} → V → 0`
  over `R` (base changed) and over `S`, given `eV : S ⊗ V ≃ V_S` compatible with `π₀` (`heV`);
* `eT : S ⊗ PUnit ≃ PUnit`.

These are exactly the hypotheses of `gStep_tr` for comparing the base change of `stepW`
(`gStep_bc`, `gStep_compIso`) with the step over `S`. The assembled comparison `stepW_bc` is not
yet stated in a form that elaborates under the default limits; see the status doc (MT7c).
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC


namespace GDivBC

variable {R : Type u} [CommRing R] [Nontrivial R] (S : Type u) [CommRing S] [Algebra R S]
  [Nontrivial S]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
  {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V] [Module.Projective R G.V]
  {v : ℕ} (hV : HasRank (R := R) G.V v)
  {A0S A1S : Type u} [CommRing A0S] [Algebra S A0S] [CommRing A1S] [Algebra S A1S]
  {B'S BS : CBun S A0S A1S} (GS : GDiv B'S BS) [Module.Finite S GS.V] [Module.Projective S GS.V]
  (hVS : HasRank (R := S) GS.V v)
  (c0' : S ⊗[R] (B'.M0 × B'.M1) ≃ₗ[S] (B'S.M0 × B'S.M1)) (c1' : S ⊗[R] B'.M01 ≃ₗ[S] B'S.M01)
  (hc' : c1'.toLinearMap ∘ₗ (cech2 B'.r0 B'.r1).baseChange S =
    cech2 B'S.r0 B'S.r1 ∘ₗ c0'.toLinearMap)
  (c0 : S ⊗[R] (B.M0 × B.M1) ≃ₗ[S] (BS.M0 × BS.M1)) (c1 : S ⊗[R] B.M01 ≃ₗ[S] BS.M01)
  (hc : c1.toLinearMap ∘ₗ (cech2 B.r0 B.r1).baseChange S = cech2 BS.r0 BS.r1 ∘ₗ c0.toLinearMap)
  {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)

/-- The base-changed window, on `B'_S`. -/
def fS : (Fin k → S) →ₗ[S] B'S.M01 :=
  c1'.toLinearMap ∘ₗ f.baseChange S ∘ₗ (piScalarRight R S S (Fin k)).symm.toLinearMap

lemma fS_comp : fS S c1' f ∘ₗ (piScalarRight R S S (Fin k)).toLinearMap =
    c1'.toLinearMap ∘ₗ f.baseChange S := by
  ext x
  simp only [fS, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

variable [Module.Flat R B'.M01] [Module.Flat R B.M01]
  (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c)

include hc' hf in
/-- The base-changed fibre-product model of `B'`, a model of `C(B'_S)`. -/
theorem hF'bc : IsQIso ((fpD (cech2 B'.r0 B'.r1) f).baseChange S) (cech2 B'S.r0 B'S.r1)
    (c0'.toLinearMap ∘ₗ (fpU0 (cech2 B'.r0 B'.r1) f).baseChange S)
    (c1'.toLinearMap ∘ₗ f.baseChange S) :=
  ((fp_isQIso _ f hf).baseChange_of_flat S).comp (isQIso_of_iso c0' c1' hc')

include hc' hf in
/-- `S ⊗ fpP0' ≃ fpP0'_S`. -/
def e0' : S ⊗[R] fpP0 (cech2 B'.r0 B'.r1) f ≃ₗ[S] fpP0 (cech2 B'S.r0 B'S.r1) (fS S c1' f) :=
  fpEquivOf (hF'bc S c0' c1' hc' f hf) (piScalarRight R S S (Fin k)) (fS S c1' f) (fS_comp S c1' f)

include hc' hf in
lemma hfS : ∀ z, ∃ y c, z = fS S c1' f y - cech2 B'S.r0 B'S.r1 c :=
  hf_of (hF'bc S c0' c1' hc' f hf) (piScalarRight R S S (Fin k)) (fS S c1' f) (fS_comp S c1' f)

variable (hι1 : GS.ι1 ∘ₗ c1'.toLinearMap = c1.toLinearMap ∘ₗ G.ι1.baseChange S)

include hι1 in
lemma fS_comp2 : (GS.ι1 ∘ₗ fS S c1' f) ∘ₗ (piScalarRight R S S (Fin k)).toLinearMap =
    c1.toLinearMap ∘ₗ (G.ι1 ∘ₗ f).baseChange S := by
  rw [LinearMap.comp_assoc, fS_comp, ← LinearMap.comp_assoc, hι1, LinearMap.baseChange_comp,
    LinearMap.comp_assoc]

include hc hf in
/-- The base-changed fibre-product model of `B`. -/
theorem hFbc : IsQIso ((fpD (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f)).baseChange S) (cech2 BS.r0 BS.r1)
    (c0.toLinearMap ∘ₗ (fpU0 (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f)).baseChange S)
    (c1.toLinearMap ∘ₗ (G.ι1 ∘ₗ f).baseChange S) :=
  ((fp_isQIso _ _ (G.hfW f hf)).baseChange_of_flat S).comp (isQIso_of_iso c0 c1 hc)

include hc hf hι1 in
/-- `S ⊗ fpP0 ≃ fpP0_S`. -/
def e0 : S ⊗[R] fpP0 (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) ≃ₗ[S]
    fpP0 (cech2 BS.r0 BS.r1) (GS.ι1 ∘ₗ fS S c1' f) :=
  fpEquivOf (hFbc S G c0 c1 hc f hf) (piScalarRight R S S (Fin k)) (GS.ι1 ∘ₗ fS S c1' f)
    (fS_comp2 S G GS c1' c1 f hι1)

variable (hι0 : GS.ι0 ∘ₗ c0'.toLinearMap = c0.toLinearMap ∘ₗ G.ι0.baseChange S)

include hι0 in
lemma hi0 : (e0 S G GS c1' c0 c1 hc f hf hι1).toLinearMap ∘ₗ (G.mInclW f).baseChange S =
    GS.mInclW (fS S c1' f) ∘ₗ (e0' S c0' c1' hc' f hf).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]
  | tmul a p =>
  refine Subtype.ext ?_
  have h := LinearMap.congr_fun hι0 (a ⊗ₜ p.1.2)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul, e0, e0',
    fpEquivOf_apply, GDiv.mInclW, LinearMap.codRestrict_apply, LinearMap.prodMap_apply,
    LinearMap.id_apply, Submodule.subtype_apply]
  exact Prod.ext rfl h.symm

variable (eV : S ⊗[R] G.V ≃ₗ[S] GS.V)
  (heV : ∀ (x : B.M0 × B.M1) (hx : G.π0 x ∈ G.V),
    ((eV ((1 : S) ⊗ₜ[R] (⟨G.π0 x, hx⟩ : G.V)) : GS.V) : GS.K0) = GS.π0 (c0 ((1 : S) ⊗ₜ[R] x)))

include heV in
lemma hπ0 : GS.mProjW (fS S c1' f) ∘ₗ (e0 S G GS c1' c0 c1 hc f hf hι1).toLinearMap =
    eV.toLinearMap ∘ₗ (G.mProjW f).baseChange S := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]
  | tmul a p =>
  refine Subtype.ext ?_
  have hm : (G.mProjW f p) = ⟨G.π0 (p : (Fin k → R) × (B.M0 × B.M1)).2, (G.mProjW f p).2⟩ := rfl
  have h1 : a ⊗ₜ[R] G.mProjW f p = a • ((1 : S) ⊗ₜ[R] G.mProjW f p) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  have h2 : a ⊗ₜ[R] (p : (Fin k → R) × (B.M0 × B.M1)).2 =
      a • ((1 : S) ⊗ₜ[R] (p : (Fin k → R) × (B.M0 × B.M1)).2) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
  rw [h1, LinearEquiv.map_smul, Submodule.coe_smul, hm, heV]
  show GS.π0 (c0 (a ⊗ₜ[R] (p : (Fin k → R) × (B.M0 × B.M1)).2)) = _
  rw [h2, LinearEquiv.map_smul, LinearMap.map_smul]

/-- `S ⊗ PUnit ≃ PUnit`. -/
def eT : S ⊗[R] PUnit.{u + 1} ≃ₗ[S] PUnit.{u + 1} :=
  LinearEquiv.ofLinear 0 0 (LinearMap.ext fun _ => Subsingleton.elim _ _) (LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | add a b ha hb => rw [LinearMap.map_add, ha, hb, LinearMap.map_add]
    | tmul s p =>
      rw [show p = 0 from Subsingleton.elim _ _, tmul_zero, LinearMap.map_zero]; rfl)

end GDivBC

end ArithCoh.Deligne.BC
