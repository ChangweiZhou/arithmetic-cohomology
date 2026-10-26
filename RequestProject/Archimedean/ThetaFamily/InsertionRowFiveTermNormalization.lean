import RequestProject.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The normalized five-term receiver for an actual insertion-row isomorphism

Only the five module objects, four arrows, and two zero composites are opaque
at this proof boundary. The two original short complexes share literally one
middle module. The comparison and its identity middle component are supplied
by the already constructed ordered insertion row; this owner does not create
or assume an unrelated geometric comparison.

Source exactness, source finiteness, and source quotient H1 zero are derived
from the actual row isomorphism. Five genuine target finite-dimensional HR
inputs and target quotient H1 zero remain explicit. Both degree-one determinant
factors remain. The displayed five-term square retains its middle transport, and its equality
to identity is proved alongside it using both degree-zero and degree-one maps.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

private theorem originalHRFinite_of_iso
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {L L' : X.Modules} (e : L ≅ L') (k : ℕ)
    [FiniteDimensional ℂ (HR φ L' k)] : FiniteDimensional ℂ (HR φ L k) :=
  FiniteDimensional.of_injective (cohomologyEquiv φ e k).toLinearMap
    (cohomologyEquiv φ e k).injective

private theorem originalHRSubsingleton_of_iso
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {L L' : X.Modules} (e : L ≅ L') (k : ℕ)
    [Subsingleton (HR φ L' k)] : Subsingleton (HR φ L k) :=
  Function.Injective.subsingleton (cohomologyEquiv φ e k).injective

private theorem originalCohomologyEquiv_refl
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) (L : X.Modules) (k : ℕ) :
    cohomologyEquiv φ (Iso.refl L) k = LinearEquiv.refl ℂ (HR φ L k) := by
  ext x
  change ArithCoh.TwistGeneration.cohomologyLinearMap φ (𝟙 L) k x = x
  simp only [ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology.map_id,
    LinearMap.id_apply]

private theorem originalDeterminantEquiv_refl
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) (L : X.Modules) :
    determinantEquiv φ (Iso.refl L) = LinearEquiv.refl ℂ (cohomologyLine φ L) := by
  change ArithCoh.FiniteHermitian.detLineMap
    (n := Module.finrank ℂ (HR φ L 0)) (m := Module.finrank ℂ (HR φ L 1))
    (cohomologyEquiv φ (Iso.refl L) 0) (cohomologyEquiv φ (Iso.refl L) 1) = _
  simp only [originalCohomologyEquiv_refl, ArithCoh.FiniteHermitian.detLineMap_refl]

private theorem originalMiddleDeterminant_refl
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {L M Q L' Q' : X.Modules}
    (f : L ⟶ M) (g : M ⟶ Q) (w : f ≫ g = 0)
    (f' : L' ⟶ M) (g' : M ⟶ Q') (w' : f' ≫ g' = 0)
    (e : ShortComplex.mk f g w ≅ ShortComplex.mk f' g' w')
    (hmid : e.hom.τ₂ = 𝟙 M) :
    middleDeterminantTransport φ (ShortComplex.mk f g w)
      (ShortComplex.mk f' g' w') e = LinearEquiv.refl ℂ (cohomologyLine φ M) := by
  have hMiddle : ShortComplex.π₂.mapIso e = Iso.refl M := by
    apply Iso.ext
    exact hmid
  unfold middleDeterminantTransport
  exact (congrArg (fun k : M ≅ M => determinantEquiv φ k) hMiddle).trans
    (originalDeterminantEquiv_refl φ M)

variable {X : Scheme.{0}}
  [hExt : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(X, ⊤))
  {L M Q L' Q' : X.Modules}
  (f : L ⟶ M) (g : M ⟶ Q) (w : f ≫ g = 0)
  (f' : L' ⟶ M) (g' : M ⟶ Q') (w' : f' ≫ g' = 0)
  (e : ShortComplex.mk f g w ≅ ShortComplex.mk f' g' w')
  (hT : (ShortComplex.mk f' g' w').ShortExact)
  (hmid : e.hom.τ₂ = 𝟙 M)
  [hL0 : FiniteDimensional ℂ (HR φ L' 0)]
  [hL1 : FiniteDimensional ℂ (HR φ L' 1)]
  [hM0 : FiniteDimensional ℂ (HR φ M 0)]
  [hM1 : FiniteDimensional ℂ (HR φ M 1)]
  [hQ0 : FiniteDimensional ℂ (HR φ Q' 0)]
  [hQ1 : Subsingleton (HR φ Q' 1)]

local notation "S" => ShortComplex.mk f g w
local notation "T" => ShortComplex.mk f' g' w'

include hExt hL0 hL1 hM0 hM1 hQ0 hQ1 hmid in
/-- The exact donor five-term square together with the proved identity transport
on its literally unchanged middle module. Kernel and quotient maps are retained. -/
def insertionRowFiveTerm_square_and_middle :=
  let hS : (S).ShortExact := ShortComplex.shortExact_of_iso e.symm hT
  letI : FiniteDimensional ℂ (HR φ L 0) :=
    @originalHRFinite_of_iso X hExt φ L L' (ShortComplex.π₁.mapIso e) 0 hL0
  letI : FiniteDimensional ℂ (HR φ L 1) :=
    @originalHRFinite_of_iso X hExt φ L L' (ShortComplex.π₁.mapIso e) 1 hL1
  letI : FiniteDimensional ℂ (HR φ Q 0) :=
    @originalHRFinite_of_iso X hExt φ Q Q' (ShortComplex.π₃.mapIso e) 0 hQ0
  letI : Subsingleton (HR φ Q 1) :=
    @originalHRSubsingleton_of_iso X hExt φ Q Q' (ShortComplex.π₃.mapIso e) 1 hQ1
  And.intro (sequenceImageInsertion_naturality φ S hS T hT e)
    (originalMiddleDeterminant_refl φ f g w f' g' w' e hmid)

end ArithCoh.Archimedean.ThetaFamily
