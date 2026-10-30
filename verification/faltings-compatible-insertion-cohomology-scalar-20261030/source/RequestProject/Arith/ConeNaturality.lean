module

public import RequestProject.Arith.CodifferentDuality

/-!
# Naturality of the compact-cone Pontryagin duality (G12)

Let `R` be a commutative ring and consider a commuting square of `R`-linear two-term complexes

```
  P₀ --dP--> P₁
  |f₀        |f₁
  v          v
  Q₀ --dQ--> Q₁          dQ ∘ f₀ = f₁ ∘ dP.
```

We construct

* the induced maps on compact-cone cohomology `h1cmpMap : H¹_cmp(P) → H¹_cmp(Q)`,
  `[(q, x)] ↦ [(f₁ q, (f₀)_ℝ x)]`, and `h2cmpMap : H²_cmp(P) → H²_cmp(Q)`, `[y] ↦ [(f₁)_ℝ y]`;
* the induced (contravariant) maps on the reversed codifferent-dual complexes
  `revH1Map : H¹(R•(Q)) → H¹(R•(P))`, `[s] ↦ [s ∘ f₀]`, and `revH0Map : H⁰(R•(Q)) → H⁰(R•(P))`,
  `r ↦ r ∘ f₁`;

and prove **(G12)** `compactCone_pontryagin_duality_natural`: the Round-1 AC8 isomorphisms
intertwine them, i.e. for every class `s` of the dual complex of `Q` and every compact class `w`
of `P`,

  `χ^Q_s (f_* w) = χ^P_{f^* s} (w)`,

in degrees `1` and `2` (degree `0` is trivial: both sides are `0`).
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

variable (R : Type*) [CommRing R]
variable {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup Q0]
  [AddCommGroup Q1] [Module R P0] [Module R P1] [Module R Q0] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} (f0 : P0 →ₗ[R] Q0) (f1 : P1 →ₗ[R] Q1)
  (hf : dQ ∘ₗ f0 = f1 ∘ₗ dP)

include hf

lemma realMap_square (x : ℝ ⊗[ℤ] P0) :
    realMap (f1.restrictScalars ℤ) (realMap (dP.restrictScalars ℤ) x) =
      realMap (dQ.restrictScalars ℤ) (realMap (f0.restrictScalars ℤ) x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp]
  congr 2
  ext p
  exact (congrArg (fun g => g p) hf).symm

/-- The induced map on compact `1`-cocycles, `(q, x) ↦ (f₁ q, (f₀)_ℝ x)`. -/
def z1cmpMap : Z1cmp (dP.restrictScalars ℤ) →ₗ[ℤ] Z1cmp (dQ.restrictScalars ℤ) :=
  ((f1.restrictScalars ℤ).prodMap ((realMap (f0.restrictScalars ℤ)).restrictScalars ℤ)).restrict
    (by
      rintro ⟨q, x⟩ hqx
      rw [mem_Z1cmp] at hqx ⊢
      simp only [LinearMap.prodMap_apply, LinearMap.restrictScalars_apply]
      rw [← realMap_square R f0 f1 hf, ← hqx, realMap_realify]
      rfl)

/-- The induced map `H¹_cmp(P) → H¹_cmp(Q)`, `[(q, x)] ↦ [(f₁ q, (f₀)_ℝ x)]`. -/
def h1cmpMap : H1cmp (dP.restrictScalars ℤ) →ₗ[ℤ] H1cmp (dQ.restrictScalars ℤ) :=
  Submodule.mapQ _ _ (z1cmpMap R f0 f1 hf) (by
    rintro _ ⟨p, rfl⟩
    refine ⟨f0.restrictScalars ℤ p, ?_⟩
    apply Subtype.ext
    simp only [compactConeD0Z, LinearMap.codRestrict_apply, compactConeD0_apply, z1cmpMap,
      LinearMap.restrict_apply, LinearMap.prodMap_apply, LinearMap.restrictScalars_apply,
      realMap_realify, Prod.mk.injEq, and_true]
    exact congrArg (fun g => g p) hf)

/-- The induced map `H²_cmp(P) → H²_cmp(Q)`, `[y] ↦ [(f₁)_ℝ y]`. -/
def h2cmpMap : H2cmp (dP.restrictScalars ℤ) →ₗ[ℤ] H2cmp (dQ.restrictScalars ℤ) :=
  Submodule.mapQ _ _ ((realMap (f1.restrictScalars ℤ)).restrictScalars ℤ) (by
    rintro _ ⟨⟨q, x⟩, rfl⟩
    refine ⟨(f1.restrictScalars ℤ q, realMap (f0.restrictScalars ℤ) x), ?_⟩
    simp only [compactConeD1_apply, LinearMap.restrictScalars_apply, map_sub, realMap_realify]
    rw [realMap_square R f0 f1 hf])

/-- The induced map on `H¹` of the reversed codifferent-dual complexes, `[s] ↦ [s ∘ f₀]`. -/
def revH1Map : RevH1 R dQ →ₗ[R] RevH1 R dP :=
  Submodule.mapQ _ _ (LinearMap.lcomp R (Dinv ℤ R) f0) (by
    rintro _ ⟨r, rfl⟩
    refine ⟨r ∘ₗ f1, LinearMap.ext fun p => ?_⟩
    simp only [revD_apply, LinearMap.lcomp_apply, LinearMap.neg_apply, LinearMap.comp_apply]
    rw [show dQ (f0 p) = f1 (dP p) from congrArg (fun g => g p) hf])

/-- The induced map on `H⁰` of the reversed codifferent-dual complexes, `r ↦ r ∘ f₁`. -/
def revH0Map : RevH0 R dQ →ₗ[R] RevH0 R dP :=
  (LinearMap.lcomp R (Dinv ℤ R) f1).restrict (by
    intro r hr
    rw [LinearMap.mem_ker, revD_apply, neg_eq_zero] at hr ⊢
    refine LinearMap.ext fun p => ?_
    simp only [LinearMap.lcomp_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [← show dQ (f0 p) = f1 (dP p) from congrArg (fun g => g p) hf]
    exact congrArg (fun g => g (f0 p)) hr)

omit hf in
/-- The explicit form of the Round-1 degree-2 isomorphism on representatives. -/
lemma compactCone_pontryagin_duality_h2_symm_mk' (d : P0 →ₗ[R] P1) (r : RevH0 R d)
    (y : ℝ ⊗[ℤ] P1) :
    (compactCone_pontryagin_duality_h2 R d).symm r (Submodule.Quotient.mk y) =
      ((realExt (codifferentDualEquiv r.1) y : ℝ) : AddCircle (1 : ℝ)) :=
  compactCone_pontryagin_duality_h2_symm_apply R d r y

/-- **(G12), degree 2.**  `χ^Q_r ∘ f_* = χ^P_{f^* r}` on `H²_cmp(P)`. -/
theorem compactCone_pontryagin_duality_natural_h2 (r : RevH0 R dQ)
    (w : H2cmp (dP.restrictScalars ℤ)) :
    (compactCone_pontryagin_duality_h2 R dQ).symm r (h2cmpMap R f0 f1 hf w) =
      (compactCone_pontryagin_duality_h2 R dP).symm (revH0Map R f0 f1 hf r) w := by
  induction w using Submodule.Quotient.induction_on with
  | _ y =>
  rw [h2cmpMap, Submodule.mapQ_apply, compactCone_pontryagin_duality_h2_symm_mk',
    compactCone_pontryagin_duality_h2_symm_mk']
  simp only [LinearMap.restrictScalars_apply]
  rw [← LinearMap.comp_apply (realExt _), ← realExt_comp]
  rfl

/-- **(G12), degree 1.**  `χ^Q_s ∘ f_* = χ^P_{f^* s}` on `H¹_cmp(P)`. -/
theorem compactCone_pontryagin_duality_natural_h1 [TopologicalSpace P1] [TopologicalSpace Q1]
    [Module.Free ℤ P1] [Module.Finite ℤ P1] [Module.Free ℤ Q1] [Module.Finite ℤ Q1]
    (s : RevH1 R dQ) (w : H1cmp (dP.restrictScalars ℤ)) :
    (compactCone_pontryagin_duality_h1 R dQ).symm s (h1cmpMap R f0 f1 hf w) =
      (compactCone_pontryagin_duality_h1 R dP).symm (revH1Map R f0 f1 hf s) w := by
  induction s using Submodule.Quotient.induction_on with
  | _ s =>
  induction w using Submodule.Quotient.induction_on with
  | _ z =>
  rw [h1cmpMap, Submodule.mapQ_apply, revH1Map, Submodule.mapQ_apply,
    compactCone_pontryagin_duality_h1_symm_apply, compactCone_pontryagin_duality_h1_symm_apply]
  simp only [z1cmpMap, LinearMap.restrict_apply, LinearMap.prodMap_apply,
    LinearMap.restrictScalars_apply]
  rw [← LinearMap.comp_apply (realExt _), ← realExt_comp]
  rfl

/-- **(G12) Naturality of the compact-cone Pontryagin duality.**  For a commuting square of
two-term complexes, the Round-1 AC8 isomorphisms in degrees `1` and `2` intertwine the induced
compact-cone maps `f_*` with the induced reversed codifferent-dual maps `f^*`:
`χ^Q_s (f_* w) = χ^P_{f^* s} (w)`. -/
theorem compactCone_pontryagin_duality_natural [TopologicalSpace P1] [TopologicalSpace Q1]
    [Module.Free ℤ P1] [Module.Finite ℤ P1] [Module.Free ℤ Q1] [Module.Finite ℤ Q1] :
    (∀ (s : RevH1 R dQ) (w : H1cmp (dP.restrictScalars ℤ)),
      (compactCone_pontryagin_duality_h1 R dQ).symm s (h1cmpMap R f0 f1 hf w) =
        (compactCone_pontryagin_duality_h1 R dP).symm (revH1Map R f0 f1 hf s) w) ∧
    (∀ (r : RevH0 R dQ) (w : H2cmp (dP.restrictScalars ℤ)),
      (compactCone_pontryagin_duality_h2 R dQ).symm r (h2cmpMap R f0 f1 hf w) =
        (compactCone_pontryagin_duality_h2 R dP).symm (revH0Map R f0 f1 hf r) w) :=
  ⟨compactCone_pontryagin_duality_natural_h1 R f0 f1 hf,
    compactCone_pontryagin_duality_natural_h2 R f0 f1 hf⟩

end ArithCoh
