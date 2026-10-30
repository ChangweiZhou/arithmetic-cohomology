import RequestProject.Deligne.VecBundleAdd

/-!
# Kernel models and sum models (§9 inputs, B4b)

* `kerM dC v = ker(P¹ × C⁰ → C¹, (y, c) ↦ v y − d c)`: for `v : P¹ → C¹` with surjective cone
  map, `(kerM → P¹)` is a model of `C` (`ker_isQIso`), the fibre-product model of D4b-1 with an
  arbitrary `P¹`.
* **`Model.sum m n`**: for two models `m`, `n` of `C(F)`, the kernel model on `P¹_m × P¹_n`; it
  is perfect, since `0 → P⁰_m → P⁰ → P¹_n → 0` (`sumSES`). `Model.inlHom`, `Model.inrHom`:
  **strict** maps `m → m.sum n ← n`. Any two models are joined by strict maps.

General: any commutative ring.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

section Ker

variable {R : Type*} [CommRing R] {P1 C0 C1 : Type*} [AddCommGroup P1] [Module R P1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  (dC : C0 →ₗ[R] C1) (v : P1 →ₗ[R] C1)

/-- The kernel of the cone map `P¹ × C⁰ → C¹`. -/
abbrev kerM : Submodule R (P1 × C0) := LinearMap.ker (coneOut dC v)

/-- The differential `kerM → P¹` of the kernel model. -/
def kerD : kerM dC v →ₗ[R] P1 := LinearMap.fst R P1 C0 ∘ₗ (kerM dC v).subtype

/-- The map `kerM → C⁰` of the kernel model. -/
def kerU : kerM dC v →ₗ[R] C0 := LinearMap.snd R P1 C0 ∘ₗ (kerM dC v).subtype

/-- **The kernel model is a model** as soon as the cone map is surjective. -/
theorem ker_isQIso (hv : Function.Surjective (coneOut dC v)) :
    IsQIso (kerD dC v) dC (kerU dC v) v where
  inj x y h := Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  exact y := by
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.2
  surj := hv

end Ker

namespace RR.RRBunModel

variable {R : Type u} [CommRing R] {F : RRBunModel R}

/-- The degree-one map of the sum model. -/
abbrev Model.sumV (m n : F.Model) : m.P1 × n.P1 →ₗ[R] F.E01 := m.u1.coprod n.u1

lemma Model.sumV_surj (m n : F.Model) :
    Function.Surjective (coneOut (cech2 F.r0 F.r1) (m.sumV n)) := fun z => by
  obtain ⟨⟨y, c⟩, h⟩ := m.model.surj z
  exact ⟨((y, 0), c), by simpa using h⟩

/-- The inclusion `P⁰_m → kerM`, `x ↦ ((d x, 0), u⁰ x)`. -/
def Model.sumA (m n : F.Model) : m.P0 →ₗ[R] kerM (cech2 F.r0 F.r1) (m.sumV n) :=
  LinearMap.codRestrict _ ((LinearMap.inl R m.P1 n.P1 ∘ₗ m.dP).prod m.u0) fun x => by
    have := m.model.exact.apply_apply_eq_zero x
    simpa using this

/-- The projection `kerM → P¹_n`. -/
def Model.sumB (m n : F.Model) : kerM (cech2 F.r0 F.r1) (m.sumV n) →ₗ[R] n.P1 :=
  LinearMap.snd R _ _ ∘ₗ LinearMap.fst R _ _ ∘ₗ (kerM (cech2 F.r0 F.r1) (m.sumV n)).subtype

theorem Model.sumSES (m n : F.Model) : ShortExact (m.sumA n) (m.sumB n) where
  inj x y h := m.model.inj (Prod.ext (congrArg (fun z => z.1.1.1) h) (congrArg (fun z => z.1.2) h))
  exact w := by
    constructor
    · intro hw
      have hw' : w.1.1.2 = 0 := hw
      have h0 : coneOut (cech2 F.r0 F.r1) m.u1 (w.1.1.1, w.1.2) = 0 := by
        have := w.2
        simp only [LinearMap.mem_ker, coneOut_apply, LinearMap.coprod_apply, hw', map_zero,
          add_zero] at this
        simpa using this
      obtain ⟨x, hx⟩ := (m.model.exact _).mp h0
      refine ⟨x, Subtype.ext ?_⟩
      have h1 : m.dP x = w.1.1.1 := congrArg Prod.fst hx
      have h2 : m.u0 x = w.1.2 := congrArg Prod.snd hx
      exact Prod.ext (Prod.ext h1 hw'.symm) h2
    · rintro ⟨x, rfl⟩
      rfl
  surj z := by
    obtain ⟨⟨y, c⟩, h⟩ := m.model.surj (-(n.u1 z))
    refine ⟨⟨((y, z), c), ?_⟩, rfl⟩
    simp only [LinearMap.mem_ker, coneOut_apply, LinearMap.coprod_apply]
    simp only [coneOut_apply] at h
    rw [add_sub_right_comm, h, neg_add_cancel]

/-- **The sum model** of two models of `C(F)`. -/
def Model.sum (m n : F.Model) : F.Model where
  P0 := kerM (cech2 F.r0 F.r1) (m.sumV n)
  P1 := m.P1 × n.P1
  fP0 := (m.sumSES n).finite
  pP0 := (m.sumSES n).projective
  dP := kerD _ _
  u0 := kerU _ _
  u1 := m.sumV n
  model := ker_isQIso _ _ (m.sumV_surj n)
  p0 := m.p0 + n.p1
  p1 := m.p1 + n.p1
  hP0 := (m.sumSES n).hasRank m.hP0 n.hP1
  hP1 := fun p => by rw [rankAtStalk_prod, Pi.add_apply, m.hP1 p, n.hP1 p]

/-- The strict map `m → m.sum n`. -/
def Model.inlHom (m n : F.Model) : m.Hom (m.sum n) where
  g0 := m.sumA n
  g1 := LinearMap.inl R _ _
  comm := LinearMap.ext fun _ => rfl
  hu0 := LinearMap.ext fun _ => rfl
  hu1 := LinearMap.ext fun x => by simp [Model.sum]

/-- The strict map `n → m.sum n`. -/
def Model.inrHom (m n : F.Model) : n.Hom (m.sum n) where
  g0 := LinearMap.codRestrict _ ((LinearMap.inr R m.P1 n.P1 ∘ₗ n.dP).prod n.u0) fun x => by
    have := n.model.exact.apply_apply_eq_zero x
    simpa using this
  g1 := LinearMap.inr R _ _
  comm := LinearMap.ext fun _ => rfl
  hu0 := LinearMap.ext fun _ => rfl
  hu1 := LinearMap.ext fun x => by simp [Model.sum]

end RR.RRBunModel

end ArithCoh.Deligne
