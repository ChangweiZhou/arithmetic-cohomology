import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveSections
import FaltingsRRVerticalArithmeticDualIndices
import FaltingsRRVerticalCartierFiniteIndex
import FaltingsRRActualHaarChiIsoTransport
import FaltingsOriginalArithmeticTorsionFinite

/- Actual native I_V→O and its actual S6 target map
are attached to the two original Cartier rows. All free indices and torsion
orders are those of the original arithmetic maps, not generic-fibre surrogates. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.Faltings.Calculus ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.RiemannRochConstruction

section SameTargetArrow
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {A A' B : C.X.Modules}
  (f : A ⟶ B) (g : A' ⟶ B) (e : A ≅ A') (h : e.hom ≫ g = f)


#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN actualRowHq_naturality"
  err.flush

include h in
theorem actualRowHq_naturality (q : ℕ) (x : HR (baseHom C.f) A q) :
    cohomologyLinearMap (baseHom C.f) f q x =
      cohomologyLinearMap (baseHom C.f) g q (actualIsoHR C A A' e q x) := by
  change H'map ((moduleSheafToAb C.X).map f) q ⊤ x =
    H'map ((moduleSheafToAb C.X).map g) q ⊤
      (H'map ((moduleSheafToAb C.X).map e.hom) q ⊤ x)
  rw [← H'map_comp, ← Functor.map_comp, h]


#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN actualRowFreeH1_naturality"
  err.flush

include h in
theorem actualRowFreeH1_naturality
    (x : HR (baseHom C.f) A 1 ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) A 1)) :
    actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1) x =
      actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) g 1)
        (actualTorsionFreeEquiv (actualIsoHR C A A' e 1) x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change (Submodule.torsion (𝓞 K) (HR (baseHom C.f) B 1)).mkQ
        (cohomologyLinearMap (baseHom C.f) f 1 x) =
      (Submodule.torsion (𝓞 K) (HR (baseHom C.f) B 1)).mkQ
        (cohomologyLinearMap (baseHom C.f) g 1 (actualIsoHR C A A' e 1 x))
    exact congrArg (Submodule.torsion (𝓞 K) (HR (baseHom C.f) B 1)).mkQ
      (actualRowHq_naturality C f g e h 1 x)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN actualRowH0CokernelEquiv"
  err.flush


def actualRowH0CokernelEquiv :
    (HR (baseHom C.f) B 0 ⧸ LinearMap.range (cohomologyLinearMap (baseHom C.f) f 0)) ≃ₗ[𝓞 K]
      HR (baseHom C.f) B 0 ⧸ LinearMap.range (cohomologyLinearMap (baseHom C.f) g 0) :=
  actualCokernelEquivOfSquare _ _ (actualIsoHR C A A' e 0) (LinearEquiv.refl _ _)
    (actualRowHq_naturality C f g e h 0)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN actualRowFreeH1CokernelEquiv"
  err.flush


def actualRowFreeH1CokernelEquiv :
    ((HR (baseHom C.f) B 1 ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) B 1)) ⧸
      LinearMap.range (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1))) ≃ₗ[𝓞 K]
    (HR (baseHom C.f) B 1 ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) B 1)) ⧸
      LinearMap.range (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) g 1)) :=
  actualCokernelEquivOfSquare _ _ (actualTorsionFreeEquiv (actualIsoHR C A A' e 1))
    (LinearEquiv.refl _ _) (actualRowFreeH1_naturality C f g e h)
end SameTargetArrow

section NativeRows
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalIdealArrow"
  err.flush


abbrev nativeCanonicalIdealArrow :=
  immersionIdealInclusion (nativeCanonicalImmersion C x v hx)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalDualLine"
  err.flush

abbrev nativeCanonicalDualLine :=
  arithmeticSerreTarget C (nativeCanonicalIdeal C x v hx)
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalDualArrow"
  err.flush

abbrev nativeCanonicalDualArrow :=
  arithmeticSerreTargetMap C (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)
    (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X) (nativeCanonicalIdealArrow C x v hx)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalOriginalRow"
  err.flush

abbrev nativeCanonicalOriginalRow :=
  verticalCartierOriginalRow C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalUnit C) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalDualRow"
  err.flush

abbrev nativeCanonicalDualRow :=
  verticalCartierOriginalRow C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalDualLine C hregular hdim x v hx)
    (arithmeticSerreTarget_locallyRankOne C _ _)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalOriginalKernelIso"
  err.flush


def nativeCanonicalOriginalKernelIso :
    (nativeCanonicalOriginalRow C hregular hdim x v hx).X₁ ≅ nativeCanonicalIdeal C x v hx :=
  verticalCartierUnitKernelIso C.toProjectiveFlatRelativeCurve hregular hdim x v hx

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalOriginalKernelIso_inclusion"
  err.flush


theorem nativeCanonicalOriginalKernelIso_inclusion :
    (nativeCanonicalOriginalKernelIso C hregular hdim x v hx).hom ≫
      nativeCanonicalIdealArrow C x v hx = (nativeCanonicalOriginalRow C hregular hdim x v hx).f :=
  verticalCartierUnitKernelIso_inclusion C.toProjectiveFlatRelativeCurve hregular hdim x v hx

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalDualKernelIso"
  err.flush


/-- The actual S6 map into the original kernel, with its proven inverse. -/
def nativeCanonicalDualKernelIso :
    (nativeCanonicalDualRow C hregular hdim x v hx).X₁ ≅
      arithmeticSerreTarget C (nativeCanonicalUnit C) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X) := by
  letI := arithmeticSerreTargetIdealKernelMap_isIso C (nativeCanonicalImmersion C x v hx)
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)
  exact (asIso (arithmeticSerreTargetIdealKernelMap C (nativeCanonicalImmersion C x v hx)
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx))).symm

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalDualKernelIso_inclusion"
  err.flush


theorem nativeCanonicalDualKernelIso_inclusion :
    (nativeCanonicalDualKernelIso C hregular hdim x v hx).hom ≫
      nativeCanonicalDualArrow C hregular hdim x v hx =
    (nativeCanonicalDualRow C hregular hdim x v hx).f := by
  rw [show nativeCanonicalDualArrow C hregular hdim x v hx =
      arithmeticSerreTargetIdealKernelMap C (nativeCanonicalImmersion C x v hx)
        (nativeCanonicalIdeal_rankOne C hregular hdim x v hx) ≫
        (nativeCanonicalDualRow C hregular hdim x v hx).f from
    (arithmeticSerreTargetIdealKernelMap_comp_inclusion C (nativeCanonicalImmersion C x v hx)
      (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)).symm]
  change _ ≫ ((nativeCanonicalDualKernelIso C hregular hdim x v hx).inv ≫ _) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalOriginalIndex0"
  err.flush


abbrev nativeCanonicalOriginalIndex0 :=
  verticalCartierIndex0 C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalUnit C) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalOriginalIndex1"
  err.flush

abbrev nativeCanonicalOriginalIndex1 :=
  verticalCartierIndex1 C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalUnit C) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalDualIndex0"
  err.flush

abbrev nativeCanonicalDualIndex0 :=
  verticalCartierIndex0 C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalDualLine C hregular hdim x v hx) (arithmeticSerreTarget_locallyRankOne C _ _)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalDualIndex1"
  err.flush

abbrev nativeCanonicalDualIndex1 :=
  verticalCartierIndex1 C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalDualLine C hregular hdim x v hx) (arithmeticSerreTarget_locallyRankOne C _ _)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalCartier_indices_swap"
  err.flush


/-- BOTH actual native Cartier image indices swap. Injectivity and finiteness
come from the original six-term row, not assumptions about canonical degree. -/
theorem nativeCanonicalCartier_indices_swap :
    nativeCanonicalDualIndex0 C hregular hdim x v hx =
        nativeCanonicalOriginalIndex1 C hregular hdim x v hx ∧
    nativeCanonicalDualIndex1 C hregular hdim x v hx =
        nativeCanonicalOriginalIndex0 C hregular hdim x v hx := by
  let C0 := C.toProjectiveFlatRelativeCurve
  let O := nativeCanonicalUnit C
  let hO := ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X
  let f := nativeCanonicalIdealArrow C x v hx
  let hI := nativeCanonicalIdeal_rankOne C hregular hdim x v hx
  let g := nativeCanonicalDualArrow C hregular hdim x v hx
  let r := nativeCanonicalOriginalRow C hregular hdim x v hx
  let rD := nativeCanonicalDualRow C hregular hdim x v hx
  let e := nativeCanonicalOriginalKernelIso C hregular hdim x v hx
  let eD := nativeCanonicalDualKernelIso C hregular hdim x v hx
  have he := nativeCanonicalOriginalKernelIso_inclusion C hregular hdim x v hx
  have heD := nativeCanonicalDualKernelIso_inclusion C hregular hdim x v hx
  let c0 := actualRowH0CokernelEquiv C0 r.f f e he
  let c1 := actualRowFreeH1CokernelEquiv C0 r.f f e he
  let d0 := actualRowH0CokernelEquiv C0 rD.f g eD heD
  let d1 := actualRowFreeH1CokernelEquiv C0 rD.f g eD heD
  letI : Finite (HR (baseHom C0.f) r.X₂ 0 ⧸
      LinearMap.range (cohomologyLinearMap (baseHom C0.f) r.f 0)) :=
    verticalCartier_coker0_finite C0 hregular hdim x v hx O hO
  letI : Finite ((HR (baseHom C0.f) r.X₂ 1 ⧸
      Submodule.torsion (𝓞 K) (HR (baseHom C0.f) r.X₂ 1)) ⧸
      LinearMap.range (actualTorsionFreeMap (cohomologyLinearMap (baseHom C0.f) r.f 1))) :=
    verticalCartier_freeCoker1_finite C0 hregular hdim x v hx O hO
  letI : Finite (actualArithmeticH0Cokernel C f) := Finite.of_equiv _ c0.toEquiv
  letI : Finite (actualArithmeticH1FreeCokernel C f) := Finite.of_equiv _ c1.toEquiv
  have hf0 : Function.Injective (cohomologyLinearMap (baseHom C.f) f 0) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (actualIsoHR C0 _ _ e 0).surjective a
    obtain ⟨b, rfl⟩ := (actualIsoHR C0 _ _ e 0).surjective b
    apply congrArg (actualIsoHR C0 _ _ e 0)
    apply verticalCartier_f0_injective C0 hregular hdim x v hx O hO
    change cohomologyLinearMap (baseHom C.f) r.f 0 a =
      cohomologyLinearMap (baseHom C.f) r.f 0 b
    rwa [actualRowHq_naturality C0 r.f f e he 0 a,
      actualRowHq_naturality C0 r.f f e he 0 b]
  have hf1 : Function.Injective (actualTorsionFreeMap
      (cohomologyLinearMap (baseHom C.f) f 1)) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (actualTorsionFreeEquiv (actualIsoHR C0 _ _ e 1)).surjective a
    obtain ⟨b, rfl⟩ := (actualTorsionFreeEquiv (actualIsoHR C0 _ _ e 1)).surjective b
    apply congrArg (actualTorsionFreeEquiv (actualIsoHR C0 _ _ e 1))
    apply verticalCartier_free_injective C0 hregular hdim x v hx O hO
    change actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) r.f 1) a =
      actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) r.f 1) b
    rwa [actualRowFreeH1_naturality C0 r.f f e he a,
      actualRowFreeH1_naturality C0 r.f f e he b]
  have hs := actualArithmeticSerre_image_indices C hI hO f hf0 hf1
  constructor
  · exact (Nat.card_congr d0.toEquiv).trans (hs.1.trans (Nat.card_congr c1.toEquiv).symm)
  · exact (Nat.card_congr d1.toEquiv).trans (hs.2.trans (Nat.card_congr c0.toEquiv).symm)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN nativeCanonicalCartier_torsion_swap"
  err.flush


/-- BOTH torsion orders swap between the two ACTUAL Cartier rows. -/
theorem nativeCanonicalCartier_torsion_swap :
    Nat.card (Submodule.torsion (𝓞 K)
      (HR (baseHom C.f) (nativeCanonicalDualRow C hregular hdim x v hx).X₁ 1)) =
      Nat.card (Submodule.torsion (𝓞 K)
        (HR (baseHom C.f) (nativeCanonicalOriginalRow C hregular hdim x v hx).X₂ 1)) ∧
    Nat.card (Submodule.torsion (𝓞 K)
      (HR (baseHom C.f) (nativeCanonicalDualRow C hregular hdim x v hx).X₂ 1)) =
      Nat.card (Submodule.torsion (𝓞 K)
        (HR (baseHom C.f) (nativeCanonicalOriginalRow C hregular hdim x v hx).X₁ 1)) := by
  let e := actualIsoHR C.toProjectiveFlatRelativeCurve _ _
    (nativeCanonicalOriginalKernelIso C hregular hdim x v hx) 1
  let eD := actualIsoHR C.toProjectiveFlatRelativeCurve _ _
    (nativeCanonicalDualKernelIso C hregular hdim x v hx) 1
  constructor
  · exact (Nat.card_congr (actualAmbientTorsionEquiv eD).toEquiv).trans
      (actualArithmeticSerreH1Torsion_card C (nativeCanonicalUnit C) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X))
  · exact (actualArithmeticSerreH1Torsion_card C (nativeCanonicalIdeal C x v hx)
      (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)).trans
        (Nat.card_congr (actualAmbientTorsionEquiv e).toEquiv).symm

end NativeRows
end ArithCoh.Faltings.RiemannRochConstruction

/- Named full-type and transitive axiom audits for exact proof-variable binders. -/
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRowHq_naturality
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRowHq_naturality
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRowFreeH1_naturality
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRowFreeH1_naturality

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalCartier_indices_swap
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalCartier_indices_swap

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalCartier_torsion_swap
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalCartier_torsion_swap
