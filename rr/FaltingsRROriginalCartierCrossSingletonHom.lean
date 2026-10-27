import FaltingsRROriginalCartierSingletonOriginalHom
import FaltingsRROriginalPointHomogeneousSeparation

/-! SOURCE ONLY / UNCOMPILED. The original source-point Laurent κ/H on
another point's containing chart. Only the TARGET chart coordinate is
inverted. The singleton exterior coefficient is retained literally, rather
than replaced by the diagonal determinant or a trace normalization. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Opposite Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Laurent ArithCoh.CechSys
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.TwistGeneration ArithCoh.SerreLambda.ExtEquationChange
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.RRIndexedPointLaurent
open scoped Classical TensorProduct BigOperators
local macro "originalHomData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "originalHomPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    (`ArithCoh.Faltings.RRPointComparison ++ n.getId.eraseMacroScopes))
local macro "originalHomAug%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPointTotalAugmentation
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "N" => C.dimension
local notation "c" => C.codimension
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "GX" => arithmeticSerrePushforward C₀ O hO
local notation "GI" => arithmeticSerrePushforward C₀ (immersionIdealSheaf E.ι) E.cartier
local notation "uI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion E.ι)
local instance : (GX).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
local instance : (GI).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C _ E.cartier
attribute [local instance] coordinateAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local instance (n q : ℕ) : Fintype ((originalHomPoint% PointIndex) n q) :=
  (originalHomPoint% pointIndexFintype) n q
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
variable (j k : ((letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E))))
local notation "i" => (originalHomData% originalPointChart) C E σ k
local notation "T" => (originalHomData% originalPointAffineRing) C
local notation "d₀" => (originalHomData% originalPointAffineDehom) C E σ k
local notation "PolyC" => MvPolynomial (Fin (N+1)) ℂ
local notation "LA" => AddMonoidAlgebra ℂ (Fin (N+1) → ℤ)
local notation "Aᵢ" => (ell (R := ℂ) ({i} : Finset (Fin (N+1)))).range
local notation "Dᵢ" => originalCartierSingletonLaurentDehom C E σ k
local notation "Qσ" => (originalHomData% originalPointCommonPolyData) C E σ
local notation "Pσ" => (originalHomData% originalPointPolyData) C σ
local notation "GQ" => totG ℂ N Qσ (allSlots Qσ) (allSlots_ok Qσ)
local notation "GP" => totG ℂ N Pσ (allSlots Pσ) (allSlots_ok Pσ)
local notation "rankQ" m => (originalHomData% originalCommonRank) C E m
local notation "rankP" m => (originalHomData% originalRank) C m
local notation "rankK" m => (originalHomData% originalPointEquationRank) C m
local notation "indexK" m => (originalHomData% originalPointEquationIndex) C m
local macro "crossSingletonOriginal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierSingletonOriginalHom
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "crossSingletonAffine%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalPointCrossChartCone
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))

/-- Actual source-point exterior coefficient at the TARGET singleton. -/
def originalCartierCrossSingletonTopCoefficient :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  pointExteriorCoefficient ((originalHomData% originalPointChart) C E σ j)
    ((originalHomData% originalPointCoordinates) C E σ j) N {i} (by simp)
    (equationTopGenerator ℂ N)
local notation "λ" => originalCartierCrossSingletonTopCoefficient C E σ j k

/-- The original singleton functional in the target's original omega frame. -/
def originalCartierCrossAffineTopHom :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationHomTerm T N N :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.C λ • (equationTopHomEquiv T N).symm 1

private theorem crossAffineTopHom_generator :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierCrossAffineTopHom C E σ j k (equationTopGenerator T N) =
      MvPolynomial.C λ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp [originalCartierCrossAffineTopHom,equationTopHomEquiv]

def originalCartierCrossAffineTopHomAtCodimension :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationHomTerm T N (c+1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [C.codimension_add_one]
  exact originalCartierCrossAffineTopHom C E σ j k

private theorem crossTopHomBasis (n : ℕ) (hn : n = N)
    (b : (originalHomPoint% PointIndex) N n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (show EquationHomTerm T N n from by
      rw [hn]
      exact originalCartierCrossAffineTopHom C E σ j k)
      ((originalHomData% originalPointRecursiveBasis) T N n b) = MvPolynomial.C λ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  subst n
  rw [crossSingletonOriginal% originalRecursiveTopBasis]
  exact crossAffineTopHom_generator C E σ j k

private theorem crossTopLaurentBasis (n : ℕ) (hn : n = N)
    (b : Fin (rankK n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalHomData% originalPointLaurentAmb) C E σ j (n:ℤ) b {i} =
      Finsupp.single (inverseOpenExponent {i}) λ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  subst n
  rw [originalHomData% originalPointLaurentAmb,dif_pos (by simp [b.isLt])]
  simp only [Int.toNat_natCast]
  rw [crossSingletonOriginal% originalRecursiveTopBasis,
    pointLaurentComponent_apply _ _ _ _ (by simp)]
  rfl

private theorem crossSingletonXi_cancel :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    polyToL ℂ N (MvPolynomial.X i) *
      (Finsupp.single (inverseOpenExponent {i}) λ : LA) =
    polyToL ℂ N (MvPolynomial.C λ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hX : polyToL ℂ N (MvPolynomial.X i) =
      AddMonoidAlgebra.single (Pi.single i (1:ℤ)) (1:ℂ) := by
    change Finsupp.mapDomain _ (Finsupp.single _ 1) = _
    rw [Finsupp.mapDomain_single]
    congr 1
    ext v
    simp [expHom,Pi.single_apply,Finsupp.single_apply]
  rw [hX,pointLaurent_face_denominator {i} i (by simp),polyToL_C]
  simp only [Finset.erase_singleton,inverseOpenExponent,Finset.not_mem_empty,if_false]
  rfl

/-- Literal finite coordinate reconstruction of the SAME affine H. -/
private theorem crossAffineH_top_sum (a : Fin (rankQ c)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierCrossAffineTopHomAtCodimension C E σ j k
      (originalPointCrossAffineH C E σ j k c
        ((originalHomData% originalPointAffineCommonBaseChangedBasis) C E σ k c a)) =
    ∑ b : Fin (rankK (c+1)),
      d₀ ((originalHomData% originalPointHFiniteMatrix) C E σ j c b a) * MvPolynomial.C λ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [crossSingletonAffine% crossH_basis]
  have hr := congrArg
    ((originalHomData% originalPointTermMap) d₀ N (c+1))
    ((originalHomPoint% pointCoordinates_reconstruct) N N (c+1)
      ((originalHomData% originalPointCartierH) C E σ j c a))
  simp only [map_sum,originalHomData% originalPointTermMap_smul,
    ← originalHomData% originalPointRecursiveBasis_polynomial,
    originalHomData% originalPointTermMap_basis] at hr
  have ht := congrArg
    (originalCartierCrossAffineTopHomAtCodimension C E σ j k) hr
  have hb (b : (originalHomPoint% PointIndex) N (c+1)) :
      originalCartierCrossAffineTopHomAtCodimension C E σ j k
        ((originalHomData% originalPointRecursiveBasis) T N (c+1) b) = MvPolynomial.C λ := by
    simpa only [originalCartierCrossAffineTopHomAtCodimension] using
      crossTopHomBasis C E σ j k (c+1) C.codimension_add_one b
  simp only [map_sum,map_smul,smul_eq_mul,hb] at ht
  simpa only [originalPointCrossAffineHColumn,
    originalHomData% originalPointHFiniteMatrix,Equiv.sum_comp] using ht.symm

/-- The unchanged H-cochain, on the unchanged original basis, BEFORE germ
and before taking the corrected cycle. The Xi denominator cancels to one;
the retained Laurent top exponent is not normalized away. -/
theorem originalCartierCommonDualSingletonCoefficient_crossPrimitive
    (a : Fin (rankQ c)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierCommonDualSingletonCoefficient C E σ k c
      (originalCartierCommonTotalPrimitiveAtCodimension C E σ j) a =
    originalCartierCrossAffineTopHomAtCodimension C E σ j k
      (originalPointCrossAffineH C E σ j k c
        ((originalHomData% originalPointAffineCommonBaseChangedBasis) C E σ k c a)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let q : Aᵢ := (crossSingletonOriginal% originalCommonSingletonRange) C E σ k c
    (originalCartierCommonTotalPrimitiveAtCodimension C E σ j) a
  let F : PolyC := ∑ b : Fin (rankK (c+1)),
    (originalHomData% originalPointHFiniteMatrix) C E σ j c b a *
      MvPolynomial.C λ
  let Xi : Aᵢ := ⟨polyToL ℂ N (MvPolynomial.X i),
    ⟨algebraMap _ _ (MvPolynomial.X i),ell_algebraMap _ _⟩⟩
  let Fᵢ : Aᵢ := ⟨polyToL ℂ N F,⟨algebraMap _ _ F,ell_algebraMap _ F⟩⟩
  have hq : (q : LA) = ∑ b : Fin (rankK (c+1)),
      polyToL ℂ N ((originalHomData% originalPointHFiniteMatrix) C E σ j c b a) *
        (Finsupp.single (inverseOpenExponent {i}) λ : LA) := by
    change toLaurentAlg
      ((originalHomData% originalPointCartierTotalPrimitive) C E σ j (c:ℤ) a {i}) = _
    rw [originalHomData% originalPointCartierTotalPrimitive,
      dif_pos (by simp [a.isLt])]
    simp only [Int.toNat_natCast,Finset.sum_apply]
    change (∑ b : Fin (rankK (c+1)),
      polyToL ℂ N ((originalHomData% originalPointHFiniteMatrix) C E σ j c b a) *
        toLaurentAlg ((originalHomData% originalPointLaurentAmb) C E σ j
          ((c:ℤ)+1) b {i})) = _
    apply Finset.sum_congr rfl
    intro b hb
    rw [show (c:ℤ)+1 = ((c+1:ℕ):ℤ) by omega,
      crossTopLaurentBasis C E σ j k (c+1) C.codimension_add_one b]
    rfl
  have hXi : Xi * q = Fᵢ := by
    apply Subtype.ext
    change polyToL ℂ N (MvPolynomial.X i) * (q:LA) = polyToL ℂ N F
    rw [hq,Finset.mul_sum]
    simp only [F,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mul_left_comm,crossSingletonXi_cancel]
  have hd := congrArg Dᵢ hXi
  rw [map_mul] at hd
  have hDX : Dᵢ Xi = 1 := by
    simpa only [Xi,originalHomData% originalPointAffineDehom,
      MvPolynomial.eval₂Hom_X,Fin.insertNth_apply_same] using
      originalCartierSingletonLaurentDehom_polynomial C E σ k (MvPolynomial.X i)
  have hDF : Dᵢ Fᵢ = d₀ F :=
    originalCartierSingletonLaurentDehom_polynomial C E σ k F
  rw [hDX,one_mul,hDF] at hd
  change Dᵢ q = _
  rw [hd,crossAffineH_top_sum]
  simp [F,originalHomData% originalPointAffineDehom]


/-- The actual κ term on the original basechanged unit basis. -/
private theorem crossAffineKappa_top_sum (a : Fin (rankP N)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierCrossAffineTopHom C E σ j k
      (originalPointCrossAffineKappaTerm C E σ j k N
        ((originalHomData% originalPointAffineBaseChangedBasis) C E σ k N a)) =
    ∑ b : Fin (rankK N),
      d₀ ((originalHomData% originalPointKappaFiniteMatrix) C E σ j N b a) * MvPolynomial.C λ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [crossSingletonAffine% crossKappaTerm_basis]
  have hr := congrArg ((originalHomData% originalPointTermMap) d₀ N N)
    ((originalHomPoint% pointCoordinates_reconstruct) N N N
      ((originalHomData% originalPointKappaColumn) C E σ j N a))
  simp only [map_sum,originalHomData% originalPointTermMap_smul,
    ← originalHomData% originalPointRecursiveBasis_polynomial,
    originalHomData% originalPointTermMap_basis] at hr
  have ht := congrArg (originalCartierCrossAffineTopHom C E σ j k) hr
  simp only [map_sum,map_smul,smul_eq_mul,crossSingletonOriginal% originalRecursiveTopBasis,
    crossAffineTopHom_generator] at ht
  simpa only [originalPointCrossAffineKappaColumn,
    originalHomData% originalPointKappaFiniteMatrix,Equiv.sum_comp] using ht.symm

/-- Unit companion: the actual κ-transpose Laurent cochain has exactly the
original affine κ coefficient. This is not an Ext or trace normalization. -/
theorem originalCartierUnitDualSingletonCoefficient_crossKappa
    (a : Fin (rankP N)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierUnitDualSingletonCoefficient C E σ k N
      ((originalHomData% originalPointCurveTotalRepresentative) C E σ j) a =
    originalCartierCrossAffineTopHom C E σ j k
      (originalPointCrossAffineKappaTerm C E σ j k N
        ((originalHomData% originalPointAffineBaseChangedBasis) C E σ k N a)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let q : Aᵢ := (crossSingletonOriginal% originalUnitSingletonRange) C E σ k N
    ((originalHomData% originalPointCurveTotalRepresentative) C E σ j) a
  let F : PolyC := ∑ b : Fin (rankK N),
    (originalHomData% originalPointKappaFiniteMatrix) C E σ j N b a *
      MvPolynomial.C λ
  let Xi : Aᵢ := ⟨polyToL ℂ N (MvPolynomial.X i),
    ⟨algebraMap _ _ (MvPolynomial.X i),ell_algebraMap _ _⟩⟩
  let Fᵢ : Aᵢ := ⟨polyToL ℂ N F,⟨algebraMap _ _ F,ell_algebraMap _ F⟩⟩
  have hq : (q : LA) = ∑ b : Fin (rankK N),
      polyToL ℂ N ((originalHomData% originalPointKappaFiniteMatrix) C E σ j N b a) *
        (Finsupp.single (inverseOpenExponent {i}) λ : LA) := by
    change toLaurentAlg
      ((((originalHomData% originalPointKappaPolyHom) C E σ j).dual.columnMap
        ((originalHomData% originalPointLaurentAmb) C E σ j)) (N:ℤ) a {i}) = _
    rw [PolyDataHom.columnMap_apply,if_pos (by
      simpa only [PolyData.dual_rank,originalHomData% originalPointPolyData,
        s3bRank_nat] using a.isLt)]
    have hrank : ((originalHomData% originalPointEquationPolyData) C E σ j).dual.rank
        (N:ℤ) = rankK N := by
      simp [PolyData.dual_rank,originalHomData% originalPointEquationPolyData]
    simp only [hrank,Finset.sum_apply]
    change (∑ b ∈ Finset.range (rankK N),
      toLaurentAlg (((originalHomData% originalPointKappaPolyHom) C E σ j).dual.mat
        (N:ℤ) a b) *
      toLaurentAlg ((originalHomData% originalPointLaurentAmb) C E σ j (N:ℤ) b {i})) = _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro b hb
    have hmat : ((originalHomData% originalPointKappaPolyHom) C E σ j).dual.mat
        (N:ℤ) a b =
        polyToL ℂ N ((originalHomData% originalPointKappaFiniteMatrix) C E σ j N b a) := by
      simp [PolyDataHom.dual,originalHomData% originalPointKappaPolyHom,
        originalHomData% originalPointPolynomialEmbedding,b.isLt,a.isLt]
    rw [hmat,crossTopLaurentBasis C E σ j k N rfl b]
    rfl
  have hXi : Xi * q = Fᵢ := by
    apply Subtype.ext
    change polyToL ℂ N (MvPolynomial.X i) * (q:LA) = polyToL ℂ N F
    rw [hq,Finset.mul_sum]
    simp only [F,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mul_left_comm,crossSingletonXi_cancel]
  have hd := congrArg Dᵢ hXi
  rw [map_mul] at hd
  have hDX : Dᵢ Xi = 1 := by
    simpa only [Xi,originalHomData% originalPointAffineDehom,
      MvPolynomial.eval₂Hom_X,Fin.insertNth_apply_same] using
      originalCartierSingletonLaurentDehom_polynomial C E σ k (MvPolynomial.X i)
  have hDF : Dᵢ Fᵢ = d₀ F :=
    originalCartierSingletonLaurentDehom_polynomial C E σ k F
  rw [hDX,one_mul,hDF] at hd
  change Dᵢ q = _
  rw [hd,crossAffineKappa_top_sum]
  simp [F,originalHomData% originalPointAffineDehom]

end ArithCoh.Faltings.RRPointOriginalApplication
