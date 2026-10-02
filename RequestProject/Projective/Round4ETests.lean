module

public import RequestProject.Projective.P1Curve
public import RequestProject.Projective.TildeVanishing

/-!
# Round 4E tests

1. `ℙ¹_{𝓞_K}` is a `ProperFlatRelativeCurve` built from Mathlib's `Proj` and its structure
   morphism; its fibres have dimension one.
2. C7 for `ℙ¹_{𝓞_K}` (base action of the actual structure morphism): `O(0)`, `O(-2)`, `O(2)`,
   `O(-4)`.
3. The Round-4D endpoint for `ℙ¹_{𝓞_K}` with no finiteness hypothesis, for `O(-2)`.
4. The Round-4C `ℤ`-model for `ℙ¹_{𝓞_K}` via the principal curve theorem, no hypothesis.
5. Quasi-coherent affine vanishing: regression against the trivialised case (`O(n)` on `U₀`),
   and `H¹(Spec ℤ, (ℤ/2)~) = 0` (a torsion, non-free module), `H¹(Spec R, R~) = 0`.
6. The quasi-coherent Čech comparison recovers `H¹(ℙ¹, O(n))` on the standard cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField ArithCoh.P1Geom ArithCoh.SheafCoh ArithCoh.Geom
  ArithCoh.Projective

namespace ArithCoh.Curves

variable (K : Type) [Field K] [NumberField K]

/-- Test 1: the fibres of `ℙ¹_{𝓞_K} → Spec 𝓞_K` have dimension one. -/
theorem test_p1Curve_relDim (s : Spec (CommRingCat.of (𝓞 K))) :
    topologicalKrullDim ((p1Curve K).f.fiber s) = 1 :=
  (p1Curve K).relDimOne s

/-- Test 1: the structure morphism of `p1Curve K` is Mathlib's `Proj.toSpecZero` followed by
`Spec (𝓞_K[X₀,X₁])₀ ≅ Spec 𝓞_K`. -/
example : (p1Curve K).f = Proj.toSpecZero (P1Grading (𝓞 K)) ≫
    Spec.map (CommRingCat.ofHom (constZero (R := 𝓞 K))) := rfl

/-- Test 2: C7 for `O(0)`, `O(-2)`, `O(2)`, `O(-4)`. -/
theorem test_p1Curve_C7 :
    Module.Finite (𝓞 K) (HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) 0) 0) ∧
    Module.Finite (𝓞 K) (HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) 0) 1) ∧
    Module.Finite (𝓞 K) (HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) (-2)) 0) ∧
    Module.Finite (𝓞 K) (HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) (-2)) 1) ∧
    Module.Finite (𝓞 K) (HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) 2) 0) ∧
    Module.Finite (𝓞 K) (HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) (-4)) 1) :=
  ⟨p1Curve_finite_H0 K 0, p1Curve_finite_H1 K 0, p1Curve_finite_H0 K (-2),
    p1Curve_finite_H1 K (-2), p1Curve_finite_H0 K 2, p1Curve_finite_H1 K (-4)⟩

/-- Test 3: the Round-4D endpoint for `O(-2)` on `ℙ¹_{𝓞_K}`, unconditionally. -/
theorem test_p1Curve_endpoint_Ominus2 :
    ∃ M : OKGeomModel (baseHom (p1Curve K).f) (P1Twist (𝓞 K) (-2)) (p1Cover (𝓞 K)),
      Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) (-2)) 0) ∧
      Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) (-2)) 1) ∧
      FiniteProjectiveModel.CodiffDualityStatement M ∧
      ∀ M' : OKGeomModel (baseHom (p1Curve K).f) (P1Twist (𝓞 K) (-2)) (p1Cover (𝓞 K)),
        FiniteProjectiveModel.CodiffIndependenceStatement M M' :=
  p1Curve_codifferentDuality K (-2)

/-- Test 4: the Round-4C `ℤ`-linear model, through the principal curve theorem, unconditionally. -/
theorem test_p1Curve_ZModel (n : ℤ) :
    ∃ M : GeomModel (P1Twist (𝓞 K) n) (p1Cover (𝓞 K)),
      Nonempty (TwoTermH0 M.d ≃+ (modAb (P1Twist (𝓞 K) n)).H' 0 ⊤) ∧
      Nonempty (TwoTermH1 M.d ≃+ (modAb (P1Twist (𝓞 K) n)).H' 1 ⊤) :=
  (p1Curve K).curve_finiteModel_of_OK (L := P1Twist (𝓞 K) n) (p1Atlas (𝓞 K) n)
    (p1Curve_finite_H0 K n) (p1Curve_finite_H1 K n)

end ArithCoh.Curves

namespace ArithCoh.Projective

open ArithCoh.Curves

/-- Test 5a: regression — `O(n)` on `U₀` has the localization property, so the new affine
vanishing recovers `H¹(U₀, O(n)) = 0`. -/
theorem test_localizes_twist (R : Type) [CommRing R] (n : ℤ) :
    Subsingleton ((modAb (P1Twist R n)).H' 1 (U₀ R)) :=
  H1_subsingleton_of_localizesOn (X := P1Proj R) (L := P1Twist R n) (U := U₀ R)
    (isAffineOpen_U₀ R) (ModuleTrivialOn.localizesOn (isAffineOpen_U₀ R) (p1Triv₀ R n))

/-- Test 5b: `H¹(Spec ℤ, (ℤ/2ℤ)~) = 0` — a torsion (non-projective) module. -/
theorem test_tilde_torsion :
    Subsingleton ((modAb (tilde (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2)))).H' 1 ⊤) :=
  tilde_H1_subsingleton _

/-- Test 5c: `H¹(Spec R, R~) = 0`. -/
theorem test_tilde_self (R : CommRingCat.{0}) :
    Subsingleton ((modAb (tilde (ModuleCat.of R R))).H' 1 ⊤) :=
  tilde_H1_subsingleton _

/-- Test 6: the quasi-coherent Čech comparison on the standard cover of `ℙ¹`. -/
def test_cech_twist (R : Type) [CommRing R] (n : ℤ) :
    CechH1 (X := (P1Proj R).toTopCat) (modAb (P1Twist R n)) (p1Cover R).U ≃+
      (modAb (P1Twist R n)).H' 1 ⊤ :=
  cover_cechH1_equiv_of_localizesOn (p1Cover R)
    (fun i => ModuleTrivialOn.localizesOn ((p1Cover R).isAffine i) (p1Atlas R n i))

end ArithCoh.Projective
