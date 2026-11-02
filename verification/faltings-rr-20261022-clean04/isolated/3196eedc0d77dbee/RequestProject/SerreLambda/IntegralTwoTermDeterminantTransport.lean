module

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

/-- A shear in the first factor, whose determinant will be proved to be one. -/
def upperShear {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (u : B →ₗ[R] A) : (A × B) ≃ₗ[R] A × B where
  toFun z := (z.1 + u z.2, z.2)
  invFun z := (z.1 - u z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z w := by ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' r z := by ext <;> simp [smul_add]

@[simp] theorem upperShear_apply {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (u : B →ₗ[R] A) (a : A) (b : B) :
    upperShear u (a, b) = (a + u b, b) := rfl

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

section ShearDeterminant

variable {K A B : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem determinantScalar_upperShear (a : Module.Basis ι K A)
    (b : Module.Basis κ K B) (u : B →ₗ[K] A) :
    determinantScalar (a.prod b) (a.prod b) (upperShear u) = 1 := by
  unfold determinantScalar
  rw [Module.Basis.det_apply]
  have hm : (a.prod b).toMatrix (fun i => upperShear u (a.prod b i)) =
      Matrix.fromBlocks 1 (LinearMap.toMatrix b a u) 0 1 := by
    ext (i | i) (j | j) <;>
      simp [Module.Basis.toMatrix_apply, upperShear, LinearMap.toMatrix_apply,
        Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hm, Matrix.det_fromBlocks_zero₂₁]
  simp

/-- The lower triangular version, used for the identity cone. -/
def lowerShear (u : A →ₗ[K] B) : (A × B) ≃ₗ[K] A × B :=
  (LinearEquiv.prodComm K A B).trans
    ((upperShear u).trans (LinearEquiv.prodComm K B A))

@[simp] theorem lowerShear_apply (u : A →ₗ[K] B) (a : A) (b : B) :
    lowerShear u (a, b) = (a, b + u a) := rfl

theorem determinantScalar_lowerShear (a : Module.Basis ι K A)
    (b : Module.Basis κ K B) (u : A →ₗ[K] B) :
    determinantScalar (a.prod b) (a.prod b) (lowerShear u) = 1 := by
  unfold determinantScalar
  rw [Module.Basis.det_apply]
  have hm : (a.prod b).toMatrix (fun i => lowerShear u (a.prod b i)) =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix a b u) 1 := by
    ext (i | i) (j | j) <;>
      simp [Module.Basis.toMatrix_apply, lowerShear, upperShear, LinearMap.toMatrix_apply,
        Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hm, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- Simultaneously reindexing both bases preserves the coordinate scalar. -/
theorem determinantScalar_reindex {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (a : Module.Basis ι K V) (b : Module.Basis ι K W) (e : ι ≃ κ)
    (φ : V ≃ₗ[K] W) :
    determinantScalar (a.reindex e) (b.reindex e) φ = determinantScalar a b φ := by
  unfold determinantScalar
  rw [Module.Basis.det_reindex]
  congr 1
  funext i
  simp

end ShearDeterminant

section GenericProducts

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C D E F : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Base change of an actual integral product equivalence, with the canonical
tensor/product identifications made explicit. -/
def genericProdEquiv (e : (A × B) ≃ₗ[R] C × D) :
    ((K ⊗[R] A) × (K ⊗[R] B)) ≃ₗ[K] (K ⊗[R] C) × (K ⊗[R] D) :=
  (TensorProduct.prodRight R K K A B).symm.trans
    ((baseChangeEquiv (K := K) e).trans (TensorProduct.prodRight R K K C D))

@[simp] theorem genericProdEquiv_tmul (e : (A × B) ≃ₗ[R] C × D)
    (k : K) (a : A) (b : B) :
    genericProdEquiv (K := K) e (k ⊗ₜ[R] a, k ⊗ₜ[R] b) =
      (k ⊗ₜ[R] (e (a, b)).1, k ⊗ₜ[R] (e (a, b)).2) := by
  simp [genericProdEquiv, baseChangeEquiv]

theorem genericProdEquiv_trans (e : (A × B) ≃ₗ[R] C × D)
    (e' : (C × D) ≃ₗ[R] E × F) :
    genericProdEquiv (K := K) (e.trans e') =
      (genericProdEquiv (K := K) e).trans (genericProdEquiv (K := K) e') := by
  have hbc : baseChangeEquiv (K := K) (e.trans e') =
      (baseChangeEquiv (K := K) e).trans (baseChangeEquiv (K := K) e') :=
    TensorProduct.AlgebraTensorModule.congr_trans
      (LinearEquiv.refl K K) (LinearEquiv.refl K K) e e'
  unfold genericProdEquiv
  rw [hbc]
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- Base change preserves the explicit section-change shear. -/
theorem genericProdEquiv_upperShear (u : B →ₗ[R] A) :
    genericProdEquiv (K := K) (upperShear u) = upperShear (u.baseChange K) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    simpa [upperShear] using genericProdEquiv_tmul (K := K) (upperShear u) k a (0 : B)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k b
    simpa [upperShear, TensorProduct.tmul_add] using
      genericProdEquiv_tmul (K := K) (upperShear u) k (0 : A) b

/-- The generic equivalence carries the full image lattices onto one another;
this statement does not replace the integral map by an arbitrary lattice map. -/
theorem genericProdEquiv_lattices (e : (A × B) ≃ₗ[R] C × D) :
    ((canLattice R K A).prod (canLattice R K B)).map
      ((genericProdEquiv (K := K) e).toLinearMap.restrictScalars R) =
        (canLattice R K C).prod (canLattice R K D) := by
  ext ⟨z₁, z₂⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    change 1 ⊗ₜ[R] a = x at ha
    change 1 ⊗ₜ[R] b = y at hb
    subst x y
    change genericProdEquiv (K := K) e (1 ⊗ₜ[R] a, 1 ⊗ₜ[R] b) = (z₁, z₂) at h
    rw [genericProdEquiv_tmul] at h
    exact ⟨⟨(e (a, b)).1, congrArg Prod.fst h⟩,
      ⟨(e (a, b)).2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    change 1 ⊗ₜ[R] c = z₁ at hc
    change 1 ⊗ₜ[R] d = z₂ at hd
    subst z₁ z₂
    refine ⟨(1 ⊗ₜ[R] (e.symm (c, d)).1, 1 ⊗ₜ[R] (e.symm (c, d)).2),
      ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    change genericProdEquiv (K := K) e
      (1 ⊗ₜ[R] (e.symm (c, d)).1, 1 ⊗ₜ[R] (e.symm (c, d)).2) = _
    rw [genericProdEquiv_tmul, Prod.mk.eta, LinearEquiv.apply_symm_apply]

end GenericProducts

section Coordinates

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem detIdeal_reindex (b : Module.Basis ι K V) (e : ι ≃ κ)
    (Λ : Submodule R V) : detIdeal (b.reindex e) Λ = detIdeal b Λ := by
  apply le_antisymm
  · apply detIdeal_le_of_forall
    intro v hv
    exact ⟨v ∘ e, fun i => hv (e i), (b.det_reindex v e).symm⟩
  · apply detIdeal_le_of_forall
    intro v hv
    refine ⟨v ∘ e.symm, fun i => hv (e.symm i), ?_⟩
    rw [Module.Basis.det_reindex]
    simp [Function.comp_def]

/-- The ordered concatenation of two explicitly finite bases. -/
def finProdBasis {W : Type*} [AddCommGroup W] [Module K W] {m n : ℕ}
    (b : Module.Basis (Fin m) K V) (b' : Module.Basis (Fin n) K W) :
    Module.Basis (Fin (m + n)) K (V × W) :=
  (b.prod b').reindex finSumFinEquiv

end Coordinates

section ScalarLattices

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- Multiplication by an explicitly supplied, nonzero coordinate scalar.
The inverse is multiplication by its field inverse, not an arbitrary module
isomorphism chosen from an ideal-class equality. -/
def scalarLatticeEquiv (c : K) (hc : c ≠ 0) (I J : Submodule R K)
    (hJ : J = Submodule.span R {c} * I) : I ≃ₗ[R] J where
  toFun x := ⟨c * x, by
    rw [hJ]
    exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton c)) x.2⟩
  invFun y := ⟨c⁻¹ * y, by
    have hy := Eq.mp (congrArg (fun N : Submodule R K => (y : K) ∈ N) hJ) y.2
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_span_singleton_mul.mp hy
    rw [← hxy, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact hx⟩
  left_inv x := by
    apply Subtype.ext
    change c⁻¹ * (c * (x : K)) = x
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv y := by
    apply Subtype.ext
    change c * (c⁻¹ * (y : K)) = y
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  map_add' x y := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    change c * (r • (x : K)) = r • (c * x)
    simp only [Algebra.smul_def, mul_left_comm]

@[simp] theorem scalarLatticeEquiv_apply (c : K) (hc : c ≠ 0)
    (I J : Submodule R K) (hJ : J = Submodule.span R {c} * I) (x : I) :
    (scalarLatticeEquiv c hc I J hJ x : K) = c * x := rfl

@[simp] theorem scalarLatticeEquiv_one (I : Submodule R K)
    (h : I = Submodule.span R {(1 : K)} * I) :
    scalarLatticeEquiv 1 one_ne_zero I I h = LinearEquiv.refl R I := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact one_mul _

/-- Cancellation takes place in the group of actual invertible submodules,
before making any quotient by principal submodules or isomorphism classes. -/
theorem cancelDeterminantProduct (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (c : K) (hc : c ≠ 0)
    (h : (J0 : Submodule R K) * I1 = Submodule.span R {c} * ((I0 : Submodule R K) * J1)) :
    ((J0 * J1⁻¹ : (Submodule R K)ˣ) : Submodule R K) =
      Submodule.span R {c} * ((I0 * I1⁻¹ : (Submodule R K)ˣ) : Submodule R K) := by
  let u : (Submodule R K)ˣ :=
    Units.map (Submodule.spanSingleton R).toMonoidHom (Units.mk0 c hc)
  have hu : J0 * I1 = u * (I0 * J1) := Units.ext h
  have hq : J0 * J1⁻¹ = u * (I0 * I1⁻¹) := by
    calc
      J0 * J1⁻¹ = (J0 * I1) * (I1⁻¹ * J1⁻¹) := by simp [mul_assoc]
      _ = (u * (I0 * J1)) * (I1⁻¹ * J1⁻¹) := congrArg (· * (I1⁻¹ * J1⁻¹)) hu
      _ = u * (I0 * I1⁻¹) := by
        simp only [mul_assoc]
        rw [mul_left_comm J1 I1⁻¹ J1⁻¹, mul_inv_cancel, mul_one]
  exact congrArg Units.val hq

variable [FaithfulSMul R K]

/-- The canonical inverse-ideal/dual identification is induced by evaluation
through multiplication. -/
def inverseLatticeDual (I : (Submodule R K)ˣ) :
    (I⁻¹ : (Submodule R K)ˣ) ≃ₗ[R] Module.Dual R I :=
  Module.Invertible.linearEquivDual
    ((TensorProduct.comm R (I⁻¹ : (Submodule R K)ˣ) I).trans (Submodule.tensorInvEquiv I))

/-- The actual two-term determinant line, including the ordinary linear dual
of the negative-degree determinant lattice. -/
abbrev LambdaLine (I0 I1 : (Submodule R K)ˣ) := I0 ⊗[R] Module.Dual R I1

/-- Multiplication and dual evaluation identify the tensor line with its
fractional-lattice coordinates. -/
def lambdaLatticeEquiv (I0 I1 : (Submodule R K)ˣ) :
    LambdaLine I0 I1 ≃ₗ[R] (I0 * I1⁻¹ : (Submodule R K)ˣ) :=
  (TensorProduct.congr (LinearEquiv.refl R I0) (inverseLatticeDual I1).symm).trans
    (Submodule.tensorEquivMul I0 I1⁻¹)

/-- Turn an explicitly computed cone determinant scalar into an integral
map of the tensor determinant lines, using multiplication and cancellation. -/
def lambdaTransportFromScalar (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (c : K) (hc : c ≠ 0)
    (h : (J0 : Submodule R K) * I1 = Submodule.span R {c} * ((I0 : Submodule R K) * J1)) :
    LambdaLine I0 I1 ≃ₗ[R] LambdaLine J0 J1 :=
  (lambdaLatticeEquiv I0 I1).trans
    ((scalarLatticeEquiv c hc _ _ (cancelDeterminantProduct I0 I1 J0 J1 c hc h)).trans
      (lambdaLatticeEquiv J0 J1).symm)

@[simp] theorem lambdaTransportFromScalar_coordinate (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (c : K) (hc : c ≠ 0)
    (h : (J0 : Submodule R K) * I1 = Submodule.span R {c} * ((I0 : Submodule R K) * J1))
    (x : LambdaLine I0 I1) :
    (lambdaLatticeEquiv J0 J1 (lambdaTransportFromScalar I0 I1 J0 J1 c hc h x) : K) =
      c * (lambdaLatticeEquiv I0 I1 x : K) := by
  change (lambdaLatticeEquiv J0 J1 ((lambdaLatticeEquiv J0 J1).symm
    (scalarLatticeEquiv c hc _ _ (cancelDeterminantProduct I0 I1 J0 J1 c hc h)
      (lambdaLatticeEquiv I0 I1 x))) : K) = _
  rw [LinearEquiv.apply_symm_apply, scalarLatticeEquiv_apply]

@[simp] theorem lambdaTransportFromScalar_one (I0 I1 : (Submodule R K)ˣ)
    (h : (I0 : Submodule R K) * I1 = Submodule.span R {(1 : K)} *
      ((I0 : Submodule R K) * I1)) :
    lambdaTransportFromScalar I0 I1 I0 I1 1 one_ne_zero h =
      LinearEquiv.refl R (LambdaLine I0 I1) := by
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv I0 I1).injective
  apply Subtype.ext
  change (lambdaLatticeEquiv I0 I1
    (lambdaTransportFromScalar I0 I1 I0 I1 1 one_ne_zero h x) : K) =
      (lambdaLatticeEquiv I0 I1 x : K)
  rw [lambdaTransportFromScalar_coordinate, one_mul]

end ScalarLattices

section ModelData

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- A finite generic-fibre basis and the actual invertible determinant lattice.
The equality field fixes the lattice itself, not merely its Picard class. -/
structure IntegralDeterminantData where
  rank : ℕ
  basis : Module.Basis (Fin rank) K (K ⊗[R] M)
  lattice : (Submodule R K)ˣ
  lattice_eq : (lattice : Submodule R K) = detIdeal basis (canLattice R K M)

variable [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M]

/-- Over a Dedekind domain, explicit generic-fibre bases supply the required
invertible lattices without requiring an integral basis. -/
def IntegralDeterminantData.ofBasis {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    IntegralDeterminantData R K M where
  rank := n
  basis := b
  lattice := (isUnit_detIdeal b (canLattice R K M)
    (canLattice_fg R K M) (canLattice_span_eq_top R K M)).unit
  lattice_eq := IsUnit.unit_spec _

end ModelData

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

