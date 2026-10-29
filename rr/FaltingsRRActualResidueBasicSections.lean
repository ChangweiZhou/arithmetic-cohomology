import FaltingsRRActualResidueBasicRefinement
import FaltingsRRActualResidueDoublePrincipalPresentation
import Mathlib.RingTheory.Localization.BaseChange

/-! Exact original global divisor basic sections. Immediate consumer:
base-change the SAME original finite order to A_p, localize at the original
basic section and transport its produced polynomial LCI presentation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local instance actualBasicSectionsCoordinateAlgebra : Algebra (𝓞 K) Γ(E.D,⊤) :=
  coordinateAlgebra C.toProjectiveFlatRelativeCurve E

private theorem actualDivisorBasic_scalarTower (s : Γ(E.D,⊤)) :
    letI := (E.ι ≫ C.f).sectionsAlgebra (E.D.basicOpen s)
    IsScalarTower (𝓞 K) Γ(E.D,⊤) Γ(E.D,E.D.basicOpen s) := by
  letI := (E.ι ≫ C.f).sectionsAlgebra (E.D.basicOpen s)
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change ((E.ι ≫ C.f).constToPresheaf.app (op (E.D.basicOpen s))).hom r =
    (E.D.presheaf.map (homOfLE (E.D.basicOpen_le s)).op).hom
      (((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ (E.ι ≫ C.f).appTop).hom r)
  simp [Scheme.Hom.constToPresheaf,Scheme.Hom.appLE]

/-- The native O_K-algebra of actual original E-basic sections is the
localization of SAME original Γ(E,O), with its proved native scalar action. -/
def actualHorizontalBasicSectionsEquiv (s : Γ(E.D,⊤)) :=
  letI := (E.ι ≫ C.f).sectionsAlgebra (E.D.basicOpen s)
  letI := actualDivisorBasic_scalarTower C E s
  letI := (isAffineOpen_top E.D).isLocalization_basicOpen s
  (IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s)
    Γ(E.D,E.D.basicOpen s)).restrictScalars (𝓞 K)


open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Private base-change calculation consumed below on the original divisor
basic sections. It preserves the SAME base-change coefficient map. -/
private def basicBaseChangeEquiv {R B T S : Type}
    [CommRing R] [CommRing B] [CommRing T] [CommRing S]
    [Algebra R B] [Algebra R T] [Algebra R S]
    [Algebra B T] [IsScalarTower R B T]
    (s : B) [IsLocalization.Away s T] :
    letI : CommRing (Localization.Away
      (Algebra.TensorProduct.includeRight (R := R) (A := S) s)) := inferInstance
    S ⊗[R] T ≃ₐ[S] Localization.Away
      (Algebra.TensorProduct.includeRight (R := R) (A := S) s) := by
  letI : CommRing (Localization.Away
    (Algebra.TensorProduct.includeRight (R := R) (A := S) s)) := inferInstance
  let f : B ⊗[R] S →ₐ[R] T ⊗[R] S :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B T) (AlgHom.id R S)
  letI : Algebra (B ⊗[R] S) (T ⊗[R] S) := f.toRingHom.toAlgebra
  letI : IsScalarTower B (B ⊗[R] S) (T ⊗[R] S) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := B ⊗[R] S) (A := T ⊗[R] S)
      (fun b => by change (algebraMap B T b) ⊗ₜ[R] (1:S) = f (b ⊗ₜ[R] (1:S)); simp [f])
  letI : IsScalarTower S (B ⊗[R] S) (T ⊗[R] S) :=
    IsScalarTower.of_algebraMap_eq (R := S) (S := B ⊗[R] S) (A := T ⊗[R] S)
      (fun x => by change (1:T) ⊗ₜ[R] x = f ((1:B) ⊗ₜ[R] x); simp [f])
  letI : IsLocalization (Submonoid.powers (s ⊗ₜ[R] (1:S))) (T ⊗[R] S) := by
    have h := IsLocalization.tensorProduct_tensorProduct R S (.powers s) T (by
      ext x
      change f ((1:B) ⊗ₜ[R] x) = (1:T) ⊗ₜ[R] x
      simp [f])
    simpa only [Algebra.algebraMapSubmonoid_powers,
      Algebra.TensorProduct.algebraMap_apply] using h
  let e := (Algebra.TensorProduct.commRight R S B).symm
  have he : Submonoid.map e (Submonoid.powers (s ⊗ₜ[R] (1:S))) =
      Submonoid.powers (Algebra.TensorProduct.includeRight (R := R) (A := S) s) := by
    rw [Submonoid.map_powers]
    rfl
  exact (Algebra.TensorProduct.commRight R S T).trans
    (IsLocalization.algEquivOfAlgEquiv (T ⊗[R] S)
      (Localization.Away (Algebra.TensorProduct.includeRight (R := R) (A := S) s)) e he)


/-- Exact arithmetic base change of ORIGINAL divisor basic sections is
localization of SAME native A_p⊗Γ(E,O),at the image of SAME global s. -/
def actualHorizontalBasicLocalEquiv (P : Ideal (𝓞 K)) [P.IsPrime]
    (s : Γ(E.D,⊤)) :=
  letI := (E.ι ≫ C.f).sectionsAlgebra (E.D.basicOpen s)
  letI := actualDivisorBasic_scalarTower C E s
  letI := (isAffineOpen_top E.D).isLocalization_basicOpen s
  basicBaseChangeEquiv (R := 𝓞 K) (B := Γ(E.D,⊤))
    (T := Γ(E.D,E.D.basicOpen s)) (S := Localization.AtPrime P) s

private def actualDivisorSectionsCongr (U V : E.D.Opens) (h : U = V) :
    letI := (E.ι ≫ C.f).sectionsAlgebra U
    letI := (E.ι ≫ C.f).sectionsAlgebra V
    Γ(E.D,U) ≃ₐ[𝓞 K] Γ(E.D,V) := by
  subst V
  letI := (E.ι ≫ C.f).sectionsAlgebra U
  exact AlgEquiv.refl

/-- Public actual-chart specialization of the SAME section congruence
already used in the native localized presentation; no second model/map. -/
def actualHorizontalChartBasicSectionsEquiv
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens)
    (s : Γ(E.D,⊤))
    (hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ V = E.D.basicOpen s) :=
  actualDivisorSectionsCongr C E ((E.ι ≫ C.embedding) ⁻¹ᵁ V) (E.D.basicOpen s) hpre

variable [IsIntegral E.D]

/-- Produced polynomial LCI presentation on the SAME native principal
localized arithmetic order. Its original geometric scalar action, quotient
kernel and polynomial map are all produced by the actual charts; no such
presentation data is an input. SAME signed Jacobian matching remains separate. -/
def actualHorizontalNativeLocalLCIPresentation
    (P : Ideal (𝓞 K)) [P.IsPrime] (k : actualResidueFrameIndex C)
    (f : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
      ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
      (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g ≤
      actualResidueFrameOpen C E k)
    (hj : (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1)
    (s : Γ(E.D,⊤))
    (hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ
      (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g = E.D.basicOpen s) :=
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ
    (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g)
  letI := (E.ι ≫ C.f).sectionsAlgebra (E.D.basicOpen s)
  let Q := actualHorizontalDoublePrincipalLCIPresentation C E k f g hV hj
  let e := actualDivisorSectionsCongr C E _ _ hpre
  letI : CommRing (Localization.Away
    (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := Localization.AtPrime P) s)) := inferInstance
  ((Q.ofAlgEquiv e).baseChange (Localization.AtPrime P)).ofAlgEquiv
    (T := Localization.Away (Algebra.TensorProduct.includeRight
      (R := 𝓞 K) (A := Localization.AtPrime P) s))
    (actualHorizontalBasicLocalEquiv C E P s)

end ArithCoh.Faltings.RiemannRochConstruction
