module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore

public import RequestProject.SerreLambda.IntegralDeterminantLineMaps
public import RequestProject.Arith.TwoTermQuasiIso
public import RequestProject.DRR.LambdaClass
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Algebra.Module.PUnit

/-!
# Integral cone splittings and normalized determinant transport

The cone equivalence below is constructed over `R`, from an actual two-term
quasi-isomorphism. Its generic fibre is taken only after the integral splitting
has been retained. No scalar is extracted from a Picard-class equality.

We order the middle cone term as `Q⁰ × P¹`. With this order the graded correction
is `(-1)^(rank P¹ * (rank Q¹ + 1))`. For the identity this exponent is even and
the ordered cone equivalence is a determinant-one shear.
-/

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











section ConeTransport

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

variable (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

/-- The cone rank equality is deduced from the actual splitting. It is only
used to identify the two ordered `Fin` index types. -/
theorem coneRankEquality (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : p0.rank + q1.rank = q0.rank + p1.rank := by
  let e := genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s)
  have h := Fintype.card_congr ((finProdBasis p0.basis q1.basis).indexEquiv
    ((finProdBasis q0.basis p1.basis).map e.symm))
  simpa using h

/-- The coordinate determinant of the actual integral cone splitting, after
base change and ordered concatenation of the explicitly supplied bases. -/
def integralConeScalar (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : K :=
  determinantScalar
    ((finProdBasis p0.basis q1.basis).reindex
      (finCongr (coneRankEquality p0 p1 q0 q1 f hf s)))
    (finProdBasis q0.basis p1.basis)
    (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s))

/-- The accepted normalized determinant-lattice equivalence, applied directly
to the retained generic fibre of the actual integral cone splitting. -/
def integralConeDeterminantEquiv (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) :
    detIdeal ((finProdBasis p0.basis q1.basis).reindex
      (finCongr (coneRankEquality p0 p1 q0 q1 f hf s)))
      ((canLattice R K P0).prod (canLattice R K Q1)) ≃ₗ[R]
    detIdeal (finProdBasis q0.basis p1.basis)
      ((canLattice R K Q0).prod (canLattice R K P1)) :=
  integralDeterminantEquiv _ _
    (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s)) _ _
    (genericProdEquiv_lattices (orderedIntegralConeSplit f hf s))

@[simp] theorem integralConeDeterminantEquiv_apply
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f)
    (x : detIdeal ((finProdBasis p0.basis q1.basis).reindex
      (finCongr (coneRankEquality p0 p1 q0 q1 f hf s)))
      ((canLattice R K P0).prod (canLattice R K Q1))) :
    (integralConeDeterminantEquiv p0 p1 q0 q1 f hf s x : K) =
      integralConeScalar p0 p1 q0 q1 f hf s * x := rfl

theorem integralConeScalar_ne_zero (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : integralConeScalar p0 p1 q0 q1 f hf s ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- A change of integral section contributes exactly a determinant-one shear. -/
theorem integralConeScalar_section_independent (f : TwoTermHom dP dQ)
    (hf : IsQuasiIso f) (s t : IntegralConeSection f) :
    integralConeScalar p0 p1 q0 q1 f hf t = integralConeScalar p0 p1 q0 q1 f hf s := by
  let b := (finProdBasis p0.basis q1.basis).reindex
    (finCongr (coneRankEquality p0 p1 q0 q1 f hf s))
  change determinantScalar b (finProdBasis q0.basis p1.basis)
      (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf t)) =
    determinantScalar b (finProdBasis q0.basis p1.basis)
      (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s))
  rw [orderedIntegralConeSplit_change f hf s t, genericProdEquiv_trans,
    genericProdEquiv_upperShear, determinantScalar_trans b b]
  have hs : determinantScalar b b
      (upperShear ((integralConeSectionChange f hf s t).baseChange K)) = 1 := by
    rw [determinantScalar_reindex, finProdBasis, determinantScalar_reindex,
      determinantScalar_upperShear]
  rw [hs, mul_one]

/-- The exact determinant-lattice relation, including the computed scalar. -/
theorem integralConeScalar_lattices (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) :
    (q0.lattice : Submodule R K) * p1.lattice =
      Submodule.span R {integralConeScalar p0 p1 q0 q1 f hf s} *
        ((p0.lattice : Submodule R K) * q1.lattice) := by
  let b := (finProdBasis p0.basis q1.basis).reindex
    (finCongr (coneRankEquality p0 p1 q0 q1 f hf s))
  let b' := finProdBasis q0.basis p1.basis
  let e := genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s)
  have h := detIdeal_map_normalized b b' e
    ((canLattice R K P0).prod (canLattice R K Q1))
  rw [genericProdEquiv_lattices] at h
  simpa only [b, b', finProdBasis, detIdeal_reindex, detIdeal_prod,
    ← p0.lattice_eq, ← p1.lattice_eq, ← q0.lattice_eq, ← q1.lattice_eq] using h

/-- In ordered coordinates the identity cone is a lower triangular shear. -/
theorem genericOrderedCone_id (d : P0 →ₗ[R] P1) :
    genericProdEquiv (K := K) (orderedIntegralConeSplit (TwoTermHom.id d)
      (isQuasiIso_id d) (identityConeSection d)) = lowerShear (-(d.baseChange K)) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k p
    simpa [lowerShear_apply, TensorProduct.tmul_neg] using genericProdEquiv_tmul (K := K)
      (orderedIntegralConeSplit (TwoTermHom.id d) (isQuasiIso_id d) (identityConeSection d))
      k p (0 : P1)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k q
    simpa [lowerShear_apply, TensorProduct.tmul_neg] using genericProdEquiv_tmul (K := K)
      (orderedIntegralConeSplit (TwoTermHom.id d) (isQuasiIso_id d) (identityConeSection d))
      k (0 : P0) q

theorem integralConeScalar_id (d : P0 →ₗ[R] P1)
    (s : IntegralConeSection (TwoTermHom.id d)) :
    integralConeScalar p0 p1 p0 p1 (TwoTermHom.id d) (isQuasiIso_id d) s = 1 := by
  rw [integralConeScalar_section_independent p0 p1 p0 p1
    (TwoTermHom.id d) (isQuasiIso_id d) (identityConeSection d) s]
  change determinantScalar ((finProdBasis p0.basis p1.basis).reindex (Equiv.refl _))
    (finProdBasis p0.basis p1.basis)
    (genericProdEquiv (K := K) (orderedIntegralConeSplit (TwoTermHom.id d)
      (isQuasiIso_id d) (identityConeSection d))) = 1
  rw [Module.Basis.reindex_refl, genericOrderedCone_id, finProdBasis,
    determinantScalar_reindex, determinantScalar_lowerShear]

/-- The full chain homotopy, rather than just equality of cohomology maps,
supplies the determinant-one middle-cone shear. -/
theorem integralConeScalar_homotopy {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    integralConeScalar p0 p1 q0 q1 g hg t = integralConeScalar p0 p1 q0 q1 f hf s := by
  rw [integralConeScalar_section_independent p0 p1 q0 q1 g hg (homotopyConeSection H s) t]
  let b := (finProdBasis p0.basis q1.basis).reindex
    (finCongr (coneRankEquality p0 p1 q0 q1 f hf s))
  let b' := finProdBasis q0.basis p1.basis
  change determinantScalar b b'
      (genericProdEquiv (K := K) (orderedIntegralConeSplit g hg (homotopyConeSection H s))) =
    determinantScalar b b'
      (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s))
  rw [orderedIntegralConeSplit_homotopy H hf hg s, genericProdEquiv_trans,
    genericProdEquiv_upperShear, determinantScalar_trans b b' b']
  have hs : determinantScalar b' b' (upperShear (H.h.baseChange K)) = 1 := by
    dsimp only [b', finProdBasis]
    rw [determinantScalar_reindex, determinantScalar_upperShear]
  rw [hs, one_mul]

variable [FaithfulSMul R K]

/-- The normalized integral determinant-line transport of an actual
quasi-isomorphism, for a supplied integral section. All maps act on the tensor
of actual determinant lattices and their dual modules. -/
def integralTwoTermDeterminantTransport (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  (lambdaTransportFromScalar p0.lattice p1.lattice q0.lattice q1.lattice
    (integralConeScalar p0 p1 q0 q1 f hf s)
    (integralConeScalar_ne_zero p0 p1 q0 q1 f hf s)
    (integralConeScalar_lattices p0 p1 q0 q1 f hf s)).trans
      (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (p1.rank * (q1.rank + 1))))

/-- Equality of the actual integral linear equivalences, not equality of
Picard classes. -/
theorem integralTwoTermDeterminantTransport_section_independent
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s t : IntegralConeSection f) :
    integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf t =
      integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s := by
  unfold integralTwoTermDeterminantTransport
  congr 1
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv q0.lattice q1.lattice).injective
  apply Subtype.ext
  simp only [lambdaTransportFromScalar_coordinate,
    integralConeScalar_section_independent p0 p1 q0 q1 f hf s t]

/-- Identity normalization is proved for every differential and every
integral section, including nonzero and contractible differentials. -/
theorem integralTwoTermDeterminantTransport_id (d : P0 →ₗ[R] P1)
    (s : IntegralConeSection (TwoTermHom.id d)) :
    integralTwoTermDeterminantTransport p0 p1 p0 p1 (TwoTermHom.id d)
      (isQuasiIso_id d) s = LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice) := by
  unfold integralTwoTermDeterminantTransport
  have hsign : (-1 : Rˣ) ^ (p1.rank * (p1.rank + 1)) = 1 :=
    (Nat.even_mul_succ_self p1.rank).neg_one_pow
  rw [hsign]
  apply LinearEquiv.ext
  intro x
  change (1 : Rˣ) • (lambdaTransportFromScalar p0.lattice p1.lattice p0.lattice p1.lattice
    (integralConeScalar p0 p1 p0 p1 (TwoTermHom.id d) (isQuasiIso_id d) s) _ _ x) = x
  rw [one_smul]
  apply (lambdaLatticeEquiv p0.lattice p1.lattice).injective
  apply Subtype.ext
  rw [lambdaTransportFromScalar_coordinate, integralConeScalar_id, one_mul]

/-- Homotopic genuine quasi-isomorphisms induce equal normalized integral
determinant-line equivalences, independently of both integral sections. -/
theorem integralTwoTermDeterminantTransport_homotopy {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    integralTwoTermDeterminantTransport p0 p1 q0 q1 g hg t =
      integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s := by
  unfold integralTwoTermDeterminantTransport
  congr 1
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv q0.lattice q1.lattice).injective
  apply Subtype.ext
  simp only [lambdaTransportFromScalar_coordinate,
    integralConeScalar_homotopy p0 p1 q0 q1 H hf hg s t]

/-- The section-free map chooses only an integral projective splitting.
The preceding theorem proves that its value is independent of that choice. -/
def twoTermDetTransport (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    [Module.Projective R Q1] :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf (chooseIntegralConeSection f hf)

end ConeTransport

section RankOneChecks

variable (R : Type*) [CommRing R]

/-- The elementary contractible complex is chain-homotopy equivalent to zero.
This supplies genuine quasi-isomorphisms for the normalization checks. -/
def rankOneContractibleEquiv :
    TwoTermHomotopyEquiv (LinearMap.id : R →ₗ[R] R) (0 : PUnit →ₗ[R] PUnit) where
  hom := { f0 := 0, f1 := 0, comm := by simp }
  inv := { f0 := 0, f1 := 0, comm := by simp }
  homInvId := {
    h := -LinearMap.id
    h0 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id] }
  invHomId := {
    h := 0
    h0 := Subsingleton.elim _ _
    h1 := Subsingleton.elim _ _ }

def rankOneProjectionSection : IntegralConeSection (rankOneContractibleEquiv R).hom :=
  ⟨0, Subsingleton.elim _ _⟩

def rankOneInclusionSection : IntegralConeSection (rankOneContractibleEquiv R).inv :=
  ⟨LinearMap.inr R PUnit R, by ext x; simp [coneOut, rankOneContractibleEquiv]⟩

@[simp] theorem rankOneProjectionSplit_apply (p : R) (q : PUnit) :
    orderedIntegralConeSplit (rankOneContractibleEquiv R).hom
      (rankOneContractibleEquiv R).isQuasiIso (rankOneProjectionSection R) (p, q) =
        (0, -p) := by
  simp [orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    rankOneContractibleEquiv, rankOneProjectionSection]

@[simp] theorem rankOneInclusionSplit_apply (p : PUnit) (q : R) :
    orderedIntegralConeSplit (rankOneContractibleEquiv R).inv
      (rankOneContractibleEquiv R).symm.isQuasiIso (rankOneInclusionSection R) (p, q) =
        (q, 0) := by
  simp [orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    rankOneContractibleEquiv, rankOneInclusionSection]

variable (K : Type*) [Field K]

/-- The raw inverse cone split for a rank-one identity has scalar `-1`, so
identity normalization cannot be justified by declaring all cone scalars one. -/
theorem rankOne_raw_identity_sign (d : K →ₗ[K] K) :
    determinantScalar (Module.Basis.finTwoProd K) (Module.Basis.finTwoProd K)
      (integralConeSplit (TwoTermHom.id d) (isQuasiIso_id d) (identityConeSection d)) = -1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, integralConeSplit_apply, coneIn, identityConeSection]

def rankOneRightBasis : Module.Basis (Fin 1) K (K × PUnit) :=
  (Module.Basis.singleton (Fin 1) K).map (LinearEquiv.prodUnique (R := K)).symm

def rankOneLeftBasis : Module.Basis (Fin 1) K (PUnit × K) :=
  (Module.Basis.singleton (Fin 1) K).map (LinearEquiv.uniqueProd (R := K)).symm

/-- The contractible projection has raw scalar `-1`. -/
theorem rankOne_projection_scalar :
    determinantScalar (rankOneRightBasis K) (rankOneLeftBasis K)
      (orderedIntegralConeSplit (rankOneContractibleEquiv K).hom
        (rankOneContractibleEquiv K).isQuasiIso (rankOneProjectionSection K)) = -1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_one,
    Module.Basis.toMatrix_apply, rankOneRightBasis, rankOneLeftBasis,
    orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    rankOneContractibleEquiv, rankOneProjectionSection, LinearEquiv.uniqueProd,
    LinearEquiv.prodUnique]

/-- The contractible inclusion has raw scalar `1`. -/
theorem rankOne_inclusion_scalar :
    determinantScalar (rankOneLeftBasis K) (rankOneRightBasis K)
      (orderedIntegralConeSplit (rankOneContractibleEquiv K).inv
        (rankOneContractibleEquiv K).symm.isQuasiIso (rankOneInclusionSection K)) = 1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_one,
    Module.Basis.toMatrix_apply, rankOneRightBasis, rankOneLeftBasis,
    orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    rankOneContractibleEquiv, rankOneInclusionSection, LinearEquiv.uniqueProd,
    LinearEquiv.prodUnique]

/-- The graded correction sends both directions of the contractible
comparison to scalar one; its projection value is load-bearing. -/
theorem rankOne_projection_normalized :
    (-1 : K) ^ (1 * (0 + 1)) *
      determinantScalar (rankOneRightBasis K) (rankOneLeftBasis K)
        (orderedIntegralConeSplit (rankOneContractibleEquiv K).hom
          (rankOneContractibleEquiv K).isQuasiIso (rankOneProjectionSection K)) = 1 := by
  rw [rankOne_projection_scalar]
  simp

theorem rankOne_inclusion_normalized :
    (-1 : K) ^ (0 * (1 + 1)) *
      determinantScalar (rankOneLeftBasis K) (rankOneRightBasis K)
        (orderedIntegralConeSplit (rankOneContractibleEquiv K).inv
          (rankOneContractibleEquiv K).symm.isQuasiIso (rankOneInclusionSection K)) = 1 := by
  rw [rankOne_inclusion_scalar]
  simp

end RankOneChecks

end ArithCoh.SerreLambda
