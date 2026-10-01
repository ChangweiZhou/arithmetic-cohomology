module

public import RequestProject.Arith.CompactConeQuasiIso

/-!
# Representative independence of the compact-cone duality (Round 4A, part III, (D2))

Let `f : P → Q` be a chain map of `R`-linear two-term complexes whose degree-1 terms are finitely
generated free abelian groups, carrying the discrete topology.  Write

* `f_* : H^i_cmp(P) → H^i_cmp(Q)` for the induced (continuous) maps of `CompactConeQuasiIso.lean`,
* `dual(f_*) : ContChar(H^i_cmp(Q)) → ContChar(H^i_cmp(P))`, `χ ↦ χ ∘ f_*`,
* `H(f†) : H^{2-i}(Q†[1]) → H^{2-i}(P†[1])` for the maps induced by the reversed codifferent-dual
  map `f† : Q† → P†` (`revH1Map`, `revH0Map`), and
* `Φ` for the Round-1 Pontryagin/codifferent duality isomorphisms (AC8).

**(D2)** `compactCone_duality_quasiIso_natural`: the squares

```
  ContChar(H^i_cmp(Q)) --Φ_Q--> H^{2-i}(Q†[1])
        | dual(f_*)                  | H(f†)
        v                            v
  ContChar(H^i_cmp(P)) --Φ_P--> H^{2-i}(P†[1])
```

commute for `i = 1, 2` (`i = 0` is trivial: both right-hand groups are `0`), and if `f` is a
quasi-isomorphism then `dual(f_*)` is an isomorphism, hence so is `H(f†)`.  This upgrades the
Round-2 chain-map naturality `compactCone_pontryagin_duality_natural` to the representative
independent statement.  Coherence (`dualCmp1_id`, `dualCmp1_comp`, …) is also proved.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

/-- The dual of a continuous homomorphism on continuous characters, `χ ↦ χ ∘ φ`. -/
def contCharMap {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup H]
    [TopologicalSpace H] (φ : G →ₜ+ H) : ContChar H →+ ContChar G where
  toFun χ := χ.comp φ
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma contCharMap_apply {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (φ : G →ₜ+ H) (χ : ContChar H) (g : G) :
    contCharMap φ χ g = χ (φ g) := rfl

lemma contCharMap_bijective {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (φ : G →ₜ+ H) (ψ : H →ₜ+ G)
    (h₁ : ∀ g, ψ (φ g) = g) (h₂ : ∀ x, φ (ψ x) = x) : Function.Bijective (contCharMap φ) :=
  ⟨Function.LeftInverse.injective (g := contCharMap ψ) fun χ => by ext x; simp [h₂],
    Function.RightInverse.surjective (g := contCharMap ψ) fun χ => by ext x; simp [h₁]⟩

variable (R : Type*) [CommRing R]
variable {P0 P1 Q0 Q1 S0 S1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup Q0]
  [AddCommGroup Q1] [AddCommGroup S0] [AddCommGroup S1] [Module R P0] [Module R P1] [Module R Q0]
  [Module R Q1] [Module R S0] [Module R S1]
variable {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}
variable [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1]
  [TopologicalSpace S1] [DiscreteTopology S1]

namespace TwoTermHom

variable {R}

/-- `f_*` on `H¹_cmp` as a continuous homomorphism. -/
def cmp1Cont (f : TwoTermHom dP dQ) : H1cmp (dP.restrictScalars ℤ) →ₜ+ H1cmp (dQ.restrictScalars ℤ) :=
  ⟨f.cmp1.toAddMonoidHom, continuous_cmp1 f continuous_of_discreteTopology⟩

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1] in
/-- `f_*` on `H²_cmp` as a continuous homomorphism. -/
def cmp2Cont (f : TwoTermHom dP dQ) : H2cmp (dP.restrictScalars ℤ) →ₜ+ H2cmp (dQ.restrictScalars ℤ) :=
  ⟨f.cmp2.toAddMonoidHom, continuous_cmp2 f⟩

/-- `dual(f_*) : ContChar(H¹_cmp(Q)) → ContChar(H¹_cmp(P))`. -/
def dualCmp1 (f : TwoTermHom dP dQ) :
    ContChar (H1cmp (dQ.restrictScalars ℤ)) →+ ContChar (H1cmp (dP.restrictScalars ℤ)) :=
  contCharMap f.cmp1Cont

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1] in
/-- `dual(f_*) : ContChar(H²_cmp(Q)) → ContChar(H²_cmp(P))`. -/
def dualCmp2 (f : TwoTermHom dP dQ) :
    ContChar (H2cmp (dQ.restrictScalars ℤ)) →+ ContChar (H2cmp (dP.restrictScalars ℤ)) :=
  contCharMap f.cmp2Cont

omit [DiscreteTopology Q1] in
@[simp] lemma dualCmp1_apply (f : TwoTermHom dP dQ) (χ : ContChar (H1cmp (dQ.restrictScalars ℤ)))
    (w : H1cmp (dP.restrictScalars ℤ)) : f.dualCmp1 χ w = χ (f.cmp1 w) := rfl

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1] in
@[simp] lemma dualCmp2_apply (f : TwoTermHom dP dQ) (χ : ContChar (H2cmp (dQ.restrictScalars ℤ)))
    (w : H2cmp (dP.restrictScalars ℤ)) : f.dualCmp2 χ w = χ (f.cmp2 w) := rfl

/-! ### Coherence of the dual maps -/

omit [TopologicalSpace Q1] [DiscreteTopology Q1] in
variable (dP) in
theorem dualCmp1_id (χ : ContChar (H1cmp (dP.restrictScalars ℤ))) : (id dP).dualCmp1 χ = χ := by
  ext w; simp [cmp1_id]

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1] in
variable (dP) in
theorem dualCmp2_id (χ : ContChar (H2cmp (dP.restrictScalars ℤ))) : (id dP).dualCmp2 χ = χ := by
  ext w; simp [cmp2_id]

omit [DiscreteTopology S1] in
theorem dualCmp1_comp (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ)
    (χ : ContChar (H1cmp (dS.restrictScalars ℤ))) :
    (g.comp f).dualCmp1 χ = f.dualCmp1 (g.dualCmp1 χ) := by
  ext w; simp [cmp1_comp]

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1]
  [TopologicalSpace S1] [DiscreteTopology S1] in
theorem dualCmp2_comp (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ)
    (χ : ContChar (H2cmp (dS.restrictScalars ℤ))) :
    (g.comp f).dualCmp2 χ = f.dualCmp2 (g.dualCmp2 χ) := by
  ext w; simp [cmp2_comp]

end TwoTermHom

open TwoTermHom

/-! ### The commutative squares -/

section Squares

variable [Module.Free ℤ P1] [Module.Finite ℤ P1] [Module.Free ℤ Q1] [Module.Finite ℤ Q1]

omit [DiscreteTopology Q1] in
/-- **Degree-1 square.** `Φ_P ∘ dual(f_*) = H¹(f†) ∘ Φ_Q`. -/
theorem compactCone_duality_square_h1 (f : TwoTermHom dP dQ)
    (χ : ContChar (H1cmp (dQ.restrictScalars ℤ))) :
    compactCone_pontryagin_duality_h1 R dP (f.dualCmp1 χ) =
      revH1Map R f.f0 f.f1 f.comm (compactCone_pontryagin_duality_h1 R dQ χ) := by
  apply (compactCone_pontryagin_duality_h1 R dP).symm.injective
  rw [AddEquiv.symm_apply_apply]
  ext w
  rw [← compactCone_pontryagin_duality_natural_h1 R f.f0 f.f1 f.comm, AddEquiv.symm_apply_apply]
  rfl

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1]
  [Module.Free ℤ P1] [Module.Finite ℤ P1] [Module.Free ℤ Q1] [Module.Finite ℤ Q1] in
/-- **Degree-2 square.** `Φ_P ∘ dual(f_*) = H⁰(f†) ∘ Φ_Q`. -/
theorem compactCone_duality_square_h2 (f : TwoTermHom dP dQ)
    (χ : ContChar (H2cmp (dQ.restrictScalars ℤ))) :
    compactCone_pontryagin_duality_h2 R dP (f.dualCmp2 χ) =
      revH0Map R f.f0 f.f1 f.comm (compactCone_pontryagin_duality_h2 R dQ χ) := by
  apply (compactCone_pontryagin_duality_h2 R dP).symm.injective
  rw [AddEquiv.symm_apply_apply]
  ext w
  rw [← compactCone_pontryagin_duality_natural_h2 R f.f0 f.f1 f.comm, AddEquiv.symm_apply_apply]
  rfl

end Squares

/-! ### Quasi-isomorphisms: the dual maps are isomorphisms -/

section QuasiIso

variable [Module.Free ℤ P0] [Module.Finite ℤ P0] [Module.Free ℤ P1] [Module.Finite ℤ P1]
  [Module.Free ℤ Q0] [Module.Finite ℤ Q0] [Module.Free ℤ Q1] [Module.Finite ℤ Q1]

variable {R}

omit [Module.Finite ℤ Q1] in
theorem dualCmp1_bijective {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) :
    Function.Bijective f.dualCmp1 :=
  contCharMap_bijective f.cmp1Cont
    ⟨(compactConeEquiv1 f hf).symm.toLinearMap.toAddMonoidHom,
      (compactConeHomeomorph1 f hf).symm.continuous⟩
    (fun w => (compactConeEquiv1 f hf).symm_apply_apply w)
    (fun w => (compactConeEquiv1 f hf).apply_symm_apply w)

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1]
  [Module.Free ℤ P0] [Module.Finite ℤ P0] [Module.Free ℤ Q0] [Module.Finite ℤ Q0] in
theorem dualCmp2_bijective {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) :
    Function.Bijective f.dualCmp2 :=
  contCharMap_bijective f.cmp2Cont
    ⟨(compactConeEquiv2 f hf).symm.toLinearMap.toAddMonoidHom,
      (compactConeHomeomorph2 f hf).symm.continuous⟩
    (fun w => (compactConeEquiv2 f hf).symm_apply_apply w)
    (fun w => (compactConeEquiv2 f hf).apply_symm_apply w)

/-- The dual equivalence `ContChar(H¹_cmp(Q)) ≃+ ContChar(H¹_cmp(P))` of a quasi-isomorphism. -/
def dualCompactConeEquiv1 {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) :
    ContChar (H1cmp (dQ.restrictScalars ℤ)) ≃+ ContChar (H1cmp (dP.restrictScalars ℤ)) :=
  AddEquiv.ofBijective f.dualCmp1 (dualCmp1_bijective hf)

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1]
  [Module.Free ℤ P0] [Module.Finite ℤ P0] [Module.Free ℤ Q0] [Module.Finite ℤ Q0] in
/-- The dual equivalence `ContChar(H²_cmp(Q)) ≃+ ContChar(H²_cmp(P))` of a quasi-isomorphism. -/
def dualCompactConeEquiv2 {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) :
    ContChar (H2cmp (dQ.restrictScalars ℤ)) ≃+ ContChar (H2cmp (dP.restrictScalars ℤ)) :=
  AddEquiv.ofBijective f.dualCmp2 (dualCmp2_bijective hf)

variable (R)

/-- For a quasi-isomorphism, `H¹(f†) : H¹(Q†[1]) → H¹(P†[1])` is bijective. -/
theorem revH1Map_bijective {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) :
    Function.Bijective (revH1Map R f.f0 f.f1 f.comm) := by
  have h : (revH1Map R f.f0 f.f1 f.comm : RevH1 R dQ → RevH1 R dP) =
      (compactCone_pontryagin_duality_h1 R dP) ∘ f.dualCmp1 ∘
        (compactCone_pontryagin_duality_h1 R dQ).symm := by
    funext s
    simp only [Function.comp_apply]
    rw [compactCone_duality_square_h1 R f, AddEquiv.apply_symm_apply]
  rw [h]
  exact (compactCone_pontryagin_duality_h1 R dP).bijective.comp
    ((dualCmp1_bijective hf).comp (compactCone_pontryagin_duality_h1 R dQ).symm.bijective)

omit [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1] [DiscreteTopology Q1]
  [Module.Free ℤ P0] [Module.Finite ℤ P0] [Module.Free ℤ Q0] [Module.Finite ℤ Q0] in
/-- For a quasi-isomorphism, `H⁰(f†) : H⁰(Q†[1]) → H⁰(P†[1])` is bijective. -/
theorem revH0Map_bijective {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) :
    Function.Bijective (revH0Map R f.f0 f.f1 f.comm) := by
  have h : (revH0Map R f.f0 f.f1 f.comm : RevH0 R dQ → RevH0 R dP) =
      (compactCone_pontryagin_duality_h2 R dP) ∘ f.dualCmp2 ∘
        (compactCone_pontryagin_duality_h2 R dQ).symm := by
    funext s
    simp only [Function.comp_apply]
    rw [compactCone_duality_square_h2 R f, AddEquiv.apply_symm_apply]
  rw [h]
  exact (compactCone_pontryagin_duality_h2 R dP).bijective.comp
    ((dualCmp2_bijective hf).comp (compactCone_pontryagin_duality_h2 R dQ).symm.bijective)

/-- **(D2) `compactCone_duality_quasiIso_natural`.** For a quasi-isomorphism `f : P → Q` of
two-term complexes of finitely generated free abelian groups (`P¹`, `Q¹` discrete):

* (degree 1) `Φ¹_P (χ ∘ f_*) = H¹(f†)(Φ¹_Q χ)` for every continuous character `χ` of `H¹_cmp(Q)`;
* (degree 2) `Φ²_P (χ ∘ f_*) = H⁰(f†)(Φ²_Q χ)` for every continuous character `χ` of `H²_cmp(Q)`;
* the dual maps `χ ↦ χ ∘ f_*` are bijective in degrees 1 and 2;
* hence `H¹(f†)` and `H⁰(f†)` are bijective: the reversed codifferent duals of quasi-isomorphic
  models have canonically isomorphic cohomology, compatibly with the compact-cone duality.

(Degree 0 is trivial: `H²(P†[1]) = 0` by definition and `H⁰_cmp = 0` for torsion-free `P⁰`.) -/
theorem compactCone_duality_quasiIso_natural {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) :
    (∀ χ, compactCone_pontryagin_duality_h1 R dP (dualCompactConeEquiv1 hf χ) =
      revH1Map R f.f0 f.f1 f.comm (compactCone_pontryagin_duality_h1 R dQ χ)) ∧
    (∀ χ, compactCone_pontryagin_duality_h2 R dP (dualCompactConeEquiv2 hf χ) =
      revH0Map R f.f0 f.f1 f.comm (compactCone_pontryagin_duality_h2 R dQ χ)) ∧
    Function.Bijective f.dualCmp1 ∧ Function.Bijective f.dualCmp2 ∧
    Function.Bijective (revH1Map R f.f0 f.f1 f.comm) ∧
    Function.Bijective (revH0Map R f.f0 f.f1 f.comm) :=
  ⟨compactCone_duality_square_h1 R f, compactCone_duality_square_h2 R f, dualCmp1_bijective hf,
    dualCmp2_bijective hf, revH1Map_bijective R hf, revH0Map_bijective R hf⟩

end QuasiIso

end ArithCoh
