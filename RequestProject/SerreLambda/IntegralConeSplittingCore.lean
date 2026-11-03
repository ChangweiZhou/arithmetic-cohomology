module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import RequestProject.Arith.TwoTermQuasiIsoCore
public import RequestProject.DRR.LambdaClass

/-! Exact original integral cone splitting, isolated from the broad compatibility imports. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.SerreLambda
open DRR

section IntegralCone

variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The elementwise cone criterion follows from the actual maps on both
cohomology modules. In particular, no rank-only quasi-isomorphism is used. -/
theorem coneCriterion (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    IsTwoTermQuasiIso dP dQ f.f0 f.f1 where
  comm p := (f.comm_apply p).symm
  inj0 p hp hfp := by
    have h : f.H0map ⟨p, hp⟩ = 0 := Subtype.ext hfp
    exact congrArg Subtype.val (hf.1.1 (h.trans (map_zero f.H0map).symm))
  surj0 q hq := by
    obtain ⟨p, hp⟩ := hf.1.2 ⟨q, hq⟩
    exact ⟨p, p.2, congrArg Subtype.val hp⟩
  inj1 x hx := by
    have h : f.H1map (Submodule.Quotient.mk x) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range dQ)).mpr hx
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range dP)).mp
      (hf.2.1 (h.trans (map_zero f.H1map).symm))
  surj1 z := by
    obtain ⟨x, hx⟩ := hf.2.2 (Submodule.Quotient.mk z)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨x, ?_⟩
    have h : f.f1 x - z ∈ LinearMap.range dQ := (Submodule.Quotient.eq (LinearMap.range dQ)).mp hx
    simpa only [neg_sub] using (LinearMap.range dQ).neg_mem h

/-- An actual integral section of the cone quotient. -/
abbrev IntegralConeSection (f : TwoTermHom dP dQ) :=
  { s : Q1 →ₗ[R] P1 × Q0 // coneOut dQ f.f1 ∘ₗ s = LinearMap.id }

/-- Projectivity produces the section over `R`, before taking generic fibres. -/
def chooseIntegralConeSection (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    [Module.Projective R Q1] : IntegralConeSection f :=
  ⟨Classical.choose (Module.projective_lifting_property
      (coneOut dQ f.f1) LinearMap.id (coneOut_surjective (coneCriterion f hf))),
    Classical.choose_spec (Module.projective_lifting_property
      (coneOut dQ f.f1) LinearMap.id (coneOut_surjective (coneCriterion f hf)))⟩

/-- The integral inverse cone split, retained as a map rather than discarded
after passing to an equality of Picard classes. -/
def integralConeSplit (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : (P0 × Q1) ≃ₗ[R] P1 × Q0 :=
  (((cone_exact (coneCriterion f hf)).splitSurjectiveEquiv
    (coneIn_injective (coneCriterion f hf))) s).1.symm

@[simp] theorem integralConeSplit_apply (f : TwoTermHom dP dQ)
    (hf : IsQuasiIso f) (s : IntegralConeSection f) (p : P0) (q : Q1) :
    integralConeSplit f hf s (p, q) = coneIn dP f.f0 p + s.1 q := rfl

@[simp] theorem integralConeSplit_out (f : TwoTermHom dP dQ)
    (hf : IsQuasiIso f) (s : IntegralConeSection f) (z : P0 × Q1) :
    coneOut dQ f.f1 (integralConeSplit f hf s z) = z.2 := by
  have hs : coneOut dQ f.f1 (s.1 z.2) = z.2 := LinearMap.congr_fun s.2 z.2
  have hc : coneOut dQ f.f1 (coneIn dP f.f0 z.1) = 0 :=
    congr_fun (cone_exact (coneCriterion f hf)).comp_eq_zero z.1
  change coneOut dQ f.f1 (coneIn dP f.f0 z.1 + s.1 z.2) = z.2
  rw [map_add, hc, zero_add, hs]

@[simp] theorem integralConeSplit_symm_snd (f : TwoTermHom dP dQ)
    (hf : IsQuasiIso f) (s : IntegralConeSection f) (z : P1 × Q0) :
    ((integralConeSplit f hf s).symm z).2 = coneOut dQ f.f1 z := by
  rw [← integralConeSplit_out f hf s, LinearEquiv.apply_symm_apply]

/-- The change of section is the first coordinate of the second section in
the first splitting. It is an integral linear map. -/
def integralConeSectionChange (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s t : IntegralConeSection f) : Q1 →ₗ[R] P0 :=
  LinearMap.fst R P0 Q1 ∘ₗ (integralConeSplit f hf s).symm.toLinearMap ∘ₗ t.1

theorem integralConeSplit_change (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s t : IntegralConeSection f) :
    integralConeSplit f hf t =
      (upperShear (integralConeSectionChange f hf s t)).trans
        (integralConeSplit f hf s) := by
  apply LinearEquiv.ext
  rintro ⟨p, q⟩
  have ht : coneOut dQ f.f1 (t.1 q) = q := LinearMap.congr_fun t.2 q
  have he : integralConeSplit f hf s
      (integralConeSectionChange f hf s t q, q) = t.1 q := by
    have hpair : (integralConeSectionChange f hf s t q, q) =
        (integralConeSplit f hf s).symm (t.1 q) := by
      apply Prod.ext
      · rfl
      · rw [integralConeSplit_symm_snd, ht]
    rw [hpair, LinearEquiv.apply_symm_apply]
  change coneIn dP f.f0 (integralConeSectionChange f hf s t q) + s.1 q = t.1 q at he
  change coneIn dP f.f0 p + t.1 q =
    coneIn dP f.f0 (p + integralConeSectionChange f hf s t q) + s.1 q
  rw [map_add, add_assoc, he]

/-- The middle cone term ordered with the target degree zero first. -/
def orderedIntegralConeSplit (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : (P0 × Q1) ≃ₗ[R] Q0 × P1 :=
  (integralConeSplit f hf s).trans (LinearEquiv.prodComm R P1 Q0)

theorem orderedIntegralConeSplit_change (f : TwoTermHom dP dQ)
    (hf : IsQuasiIso f) (s t : IntegralConeSection f) :
    orderedIntegralConeSplit f hf t =
      (upperShear (integralConeSectionChange f hf s t)).trans
        (orderedIntegralConeSplit f hf s) := by
  rw [orderedIntegralConeSplit, integralConeSplit_change]
  rfl

/-- A canonical integral section for the identity chain map. -/
def identityConeSection (d : P0 →ₗ[R] P1) :
    IntegralConeSection (TwoTermHom.id d) :=
  ⟨LinearMap.inl R P1 P0, by ext x <;> simp [coneOut]⟩

/-- The identity split is explicitly triangular, even when `d` is nonzero. -/
@[simp] theorem orderedIntegralConeSplit_id_apply (d : P0 →ₗ[R] P1)
    (p : P0) (q : P1) :
    orderedIntegralConeSplit (TwoTermHom.id d) (isQuasiIso_id d)
      (identityConeSection d) (p, q) = (p, q - d p) := by
  simp [orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    identityConeSection, sub_eq_add_neg, add_comm]

/-- A chain homotopy gives an integral determinant-one change of the middle
cone term. Its sign follows the convention `f - g = d h + h d`. -/
def homotopyMiddleEquiv {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    (P1 × Q0) ≃ₗ[R] P1 × Q0 :=
  (LinearEquiv.prodComm R P1 Q0).trans
    ((upperShear H.h).trans (LinearEquiv.prodComm R Q0 P1))

theorem homotopyMiddle_coneOut {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) (z : P1 × Q0) :
    coneOut dQ g.f1 (homotopyMiddleEquiv H z) = coneOut dQ f.f1 z := by
  change g.f1 z.1 + dQ (z.2 + H.h z.1) = f.f1 z.1 + dQ z.2
  rw [map_add, ← H.h1_apply]
  abel

theorem homotopyMiddle_coneIn {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) (p : P0) :
    homotopyMiddleEquiv H (coneIn dP f.f0 p) = coneIn dP g.f0 p := by
  apply Prod.ext
  · rfl
  · change f.f0 p + H.h (-dP p) = g.f0 p
    rw [map_neg, ← H.h0_apply]
    abel

/-- Transport an integral section through the chain-homotopy shear. -/
def homotopyConeSection {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g)
    (s : IntegralConeSection f) : IntegralConeSection g :=
  ⟨(homotopyMiddleEquiv H).toLinearMap ∘ₗ s.1, by
    ext q
    change coneOut dQ g.f1 (homotopyMiddleEquiv H (s.1 q)) = q
    rw [homotopyMiddle_coneOut]
    exact LinearMap.congr_fun s.2 q⟩

theorem integralConeSplit_homotopy {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) :
    integralConeSplit g hg (homotopyConeSection H s) =
      (integralConeSplit f hf s).trans (homotopyMiddleEquiv H) := by
  apply LinearEquiv.ext
  rintro ⟨p, q⟩
  change coneIn dP g.f0 p + homotopyMiddleEquiv H (s.1 q) =
    homotopyMiddleEquiv H (coneIn dP f.f0 p + s.1 q)
  rw [map_add, homotopyMiddle_coneIn]

theorem orderedIntegralConeSplit_homotopy {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) :
    orderedIntegralConeSplit g hg (homotopyConeSection H s) =
      (orderedIntegralConeSplit f hf s).trans (upperShear H.h) := by
  rw [orderedIntegralConeSplit, integralConeSplit_homotopy H hf hg s]
  apply LinearEquiv.ext
  intro z
  rfl

end IntegralCone

end ArithCoh.SerreLambda
