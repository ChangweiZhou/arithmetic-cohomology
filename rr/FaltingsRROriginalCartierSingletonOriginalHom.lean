import FaltingsRROriginalCartierSingletonDehom

/-! SOURCE ONLY / UNCOMPILED.
The actual singleton coefficient of the retained H cochain is the retained
H-transpose top coefficient.  The only denominator cleared is the original
Xi.  In particular this computation does not evaluate the full Laurent ring
at a point, choose a representative, or alter the original top orientation.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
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
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local instance (n q : ℕ) : Fintype ((originalHomPoint% PointIndex) n q) :=
  (originalHomPoint% pointIndexFintype) n q
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
variable (k : (primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E)))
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
local notation "e" => (originalHomData% originalPointLaurentTopExponent) C E σ k

private def originalCommonSingletonRange (m : ℕ) (x : (GQ).X (m:ℤ))
    (a : Fin (rankQ m)) : Aᵢ :=
  ⟨toLaurentAlg (x.val (m:ℤ) a {i}),
    (originalHomAug% originalPointTotalLaurent_mem_range) C E σ k _
      (((x.property (m:ℤ) a).1 (by
        simpa only [allSlots,originalHomData% originalPointCommonPolyData,
          commonTwistPolyData,commonTwistRank_nat] using a.isLt)).1 {i})⟩

/-- Additivity on the same original common total term, before taking cycles. -/
theorem originalCartierCommonDualSingletonCoefficient_add (m : ℕ)
    (x y : (GQ).X (m:ℤ)) (a : Fin (rankQ m)) :
    originalCartierCommonDualSingletonCoefficient C E σ k m (x+y) a =
      originalCartierCommonDualSingletonCoefficient C E σ k m x a +
      originalCartierCommonDualSingletonCoefficient C E σ k m y a := by
  change Dᵢ (originalCommonSingletonRange C E σ k m x a +
    originalCommonSingletonRange C E σ k m y a) = _
  exact map_add Dᵢ _ _

/-- The coefficient scalar is the original constant polynomial, not point
or residue evaluation. -/
theorem originalCartierCommonDualSingletonCoefficient_smul (m : ℕ)
    (z : ℂ) (x : (GQ).X (m:ℤ)) (a : Fin (rankQ m)) :
    originalCartierCommonDualSingletonCoefficient C E σ k m (z • x) a =
      MvPolynomial.C z * originalCartierCommonDualSingletonCoefficient C E σ k m x a := by
  let zᵢ : Aᵢ := ⟨polyToL ℂ N (MvPolynomial.C z),
    ⟨algebraMap _ _ (MvPolynomial.C z),ell_algebraMap _ _⟩⟩
  have hz : originalCommonSingletonRange C E σ k m (z • x) a =
      zᵢ * originalCommonSingletonRange C E σ k m x a := by
    apply Subtype.ext
    change z • toLaurentAlg (x.val (m:ℤ) a {i}) =
      polyToL ℂ N (MvPolynomial.C z) * toLaurentAlg (x.val (m:ℤ) a {i})
    rw [polyToL_C,Algebra.smul_def]
  change Dᵢ (originalCommonSingletonRange C E σ k m (z • x) a) = _
  rw [hz,map_mul]
  have hd := originalCartierSingletonLaurentDehom_polynomial C E σ k (MvPolynomial.C z)
  simpa only [zᵢ,originalHomData% originalPointAffineDehom,
    MvPolynomial.eval₂Hom_C] using congrArg
      (fun t => t * Dᵢ (originalCommonSingletonRange C E σ k m x a)) hd

private def originalUnitSingletonRange (m : ℕ) (x : (GP).X (m:ℤ))
    (a : Fin (rankP m)) : Aᵢ :=
  ⟨toLaurentAlg (x.val (m:ℤ) a {i}),
    (originalHomAug% originalPointTotalLaurent_mem_range) C E σ k _
      (((x.property (m:ℤ) a).1 (by
        simpa only [allSlots,originalHomData% originalPointPolyData,
          s3bRank_nat] using a.isLt)).1 {i})⟩

/-- Unsigned original unit q=0 singleton coefficient on every total cochain. -/
def originalCartierUnitDualSingletonCoefficient (m : ℕ)
    (x : (GP).X (m:ℤ)) (a : Fin (rankP m)) : T :=
  Dᵢ (originalUnitSingletonRange C E σ k m x a)

theorem originalCartierUnitDualSingletonCoefficient_add (m : ℕ)
    (x y : (GP).X (m:ℤ)) (a : Fin (rankP m)) :
    originalCartierUnitDualSingletonCoefficient C E σ k m (x+y) a =
      originalCartierUnitDualSingletonCoefficient C E σ k m x a +
      originalCartierUnitDualSingletonCoefficient C E σ k m y a := by
  change Dᵢ (originalUnitSingletonRange C E σ k m x a +
    originalUnitSingletonRange C E σ k m y a) = _
  exact map_add Dᵢ _ _

theorem originalCartierUnitDualSingletonCoefficient_smul (m : ℕ)
    (z : ℂ) (x : (GP).X (m:ℤ)) (a : Fin (rankP m)) :
    originalCartierUnitDualSingletonCoefficient C E σ k m (z • x) a =
      MvPolynomial.C z * originalCartierUnitDualSingletonCoefficient C E σ k m x a := by
  let zᵢ : Aᵢ := ⟨polyToL ℂ N (MvPolynomial.C z),
    ⟨algebraMap _ _ (MvPolynomial.C z),ell_algebraMap _ _⟩⟩
  have hz : originalUnitSingletonRange C E σ k m (z • x) a =
      zᵢ * originalUnitSingletonRange C E σ k m x a := by
    apply Subtype.ext
    change z • toLaurentAlg (x.val (m:ℤ) a {i}) =
      polyToL ℂ N (MvPolynomial.C z) * toLaurentAlg (x.val (m:ℤ) a {i})
    rw [polyToL_C,Algebra.smul_def]
  change Dᵢ (originalUnitSingletonRange C E σ k m (z • x) a) = _
  rw [hz,map_mul]
  have hd := originalCartierSingletonLaurentDehom_polynomial C E σ k (MvPolynomial.C z)
  simpa only [zᵢ,originalHomData% originalPointAffineDehom,
    MvPolynomial.eval₂Hom_C] using congrArg
      (fun t => t * Dᵢ (originalUnitSingletonRange C E σ k m x a)) hd

/-- This is only the original codimension transport. Its underlying Amb is
literally originalPointCartierTotalPrimitive, with no scalar or boundary. -/
def originalCartierCommonTotalPrimitiveAtCodimension : (GQ).X (c:ℤ) :=
  ⟨(originalHomData% originalPointCartierTotalPrimitive) C E σ k,by
    have hc : (N:ℤ)-1 = (c:ℤ) := by have := C.codimension_add_one; omega
    simpa only [hc] using
      (originalHomData% originalPointCartierTotalPrimitive_mem) C E σ k⟩

private theorem originalRecursiveTopBasis (B : Type) [CommRing B] :
    ∀ n (b : (originalHomPoint% PointIndex) n n),
    (originalHomData% originalPointRecursiveBasis) B n n b = equationTopGenerator B n := by
  intro n
  induction n with
  | zero =>
    intro b
    apply (equationTopEquiv B 0).injective
    rw [equationTopEquiv_generator]
    rfl
  | succ n ih =>
    intro b
    rcases b with b | b
    · have hb := (originalHomData% originalPointIndex_degree_le) n (n+1) b
      omega
    · apply (equationTopEquiv B (n+1)).injective
      rw [equationTopEquiv_generator]
      change equationTopEquiv B n
        ((originalHomData% originalPointRecursiveBasis) B n n b) = 1
      rw [ih,equationTopEquiv_generator]

private theorem originalTopHomBasis (n : ℕ) (hn : n = N)
    (b : (originalHomPoint% PointIndex) N n) :
    (show EquationHomTerm T N n from by
      rw [hn]
      exact (originalHomData% originalPointAffineTopHom) C E σ k)
      ((originalHomData% originalPointRecursiveBasis) T N n b) = (-1:T)^e := by
  subst n
  rw [originalRecursiveTopBasis]
  exact (originalHomData% originalPointAffineTopHom_generator) C E σ k

private theorem originalTopLaurentBasis (n : ℕ) (hn : n = N)
    (b : Fin (rankK n)) :
    (originalHomData% originalPointLaurentAmb) C E σ k (n:ℤ) b {i} =
      Finsupp.single (inverseOpenExponent {i}) ((-1:ℂ)^e) := by
  subst n
  rw [originalHomData% originalPointLaurentAmb,dif_pos (by simp [b.isLt])]
  simp only [Int.toNat_natCast]
  rw [originalRecursiveTopBasis]
  exact (originalHomData% originalPointLaurentTop_singleton) C E σ k

private theorem originalSingletonXi_cancel :
    polyToL ℂ N (MvPolynomial.X i) *
      (Finsupp.single (inverseOpenExponent {i}) ((-1:ℂ)^e) : LA) =
    polyToL ℂ N (MvPolynomial.C ((-1:ℂ)^e)) := by
  have hX : polyToL ℂ N (MvPolynomial.X i) =
      AddMonoidAlgebra.single (Pi.single i (1:ℤ)) (1:ℂ) := by
    change Finsupp.mapDomain _ (Finsupp.single _ 1) = _
    rw [Finsupp.mapDomain_single]
    congr 1
    ext v
    simp [expHom,Pi.single_apply,Finsupp.single_apply]
  rw [hX,pointLaurent_face_denominator {i} i (by simp),polyToL_C]
  simp only [Finset.erase_singleton,inverseOpenExponent,Finset.not_mem_empty,
    if_false]
  rfl

/-- Literal finite coordinate reconstruction of the SAME affine H. -/
private theorem originalAffineH_top_sum (a : Fin (rankQ c)) :
    (originalHomData% originalPointAffineTopHomAtCodimension) C E σ k
      ((originalHomData% originalPointAffineH) C E σ k c
        ((originalHomData% originalPointAffineCommonBaseChangedBasis) C E σ k c a)) =
    ∑ b : Fin (rankK (c+1)),
      d₀ ((originalHomData% originalPointHFiniteMatrix) C E σ k c b a) * (-1:T)^e := by
  rw [originalHomData% originalPointAffineH_basis]
  have hr := congrArg
    ((originalHomData% originalPointTermMap) d₀ N (c+1))
    ((originalHomPoint% pointCoordinates_reconstruct) N N (c+1)
      ((originalHomData% originalPointCartierH) C E σ k c a))
  simp only [map_sum,originalHomData% originalPointTermMap_smul,
    ← originalHomData% originalPointRecursiveBasis_polynomial,
    originalHomData% originalPointTermMap_basis] at hr
  have ht := congrArg
    ((originalHomData% originalPointAffineTopHomAtCodimension) C E σ k) hr
  have hb (b : (originalHomPoint% PointIndex) N (c+1)) :
      (originalHomData% originalPointAffineTopHomAtCodimension) C E σ k
        ((originalHomData% originalPointRecursiveBasis) T N (c+1) b) = (-1:T)^e := by
    simpa only [originalHomData% originalPointAffineTopHomAtCodimension] using
      originalTopHomBasis C E σ k (c+1) C.codimension_add_one b
  simp only [map_sum,map_smul,smul_eq_mul,hb] at ht
  simpa only [originalHomData% originalPointAffineHColumn,
    originalHomData% originalPointHFiniteMatrix,Equiv.sum_comp] using ht.symm

/-- The unchanged H-cochain, on the unchanged original basis, BEFORE germ
and before taking the corrected cycle. The Xi denominator cancels to one;
the retained Laurent top exponent is not normalized away. -/
theorem originalCartierCommonDualSingletonCoefficient_primitive
    (a : Fin (rankQ c)) :
    originalCartierCommonDualSingletonCoefficient C E σ k c
      (originalCartierCommonTotalPrimitiveAtCodimension C E σ k) a =
    (originalHomData% originalPointAffineTopHomAtCodimension) C E σ k
      ((originalHomData% originalPointAffineH) C E σ k c
        ((originalHomData% originalPointAffineCommonBaseChangedBasis) C E σ k c a)) := by
  let q : Aᵢ := originalCommonSingletonRange C E σ k c
    (originalCartierCommonTotalPrimitiveAtCodimension C E σ k) a
  let F : PolyC := ∑ b : Fin (rankK (c+1)),
    (originalHomData% originalPointHFiniteMatrix) C E σ k c b a *
      MvPolynomial.C ((-1:ℂ)^e)
  let Xi : Aᵢ := ⟨polyToL ℂ N (MvPolynomial.X i),
    ⟨algebraMap _ _ (MvPolynomial.X i),ell_algebraMap _ _⟩⟩
  let Fᵢ : Aᵢ := ⟨polyToL ℂ N F,⟨algebraMap _ _ F,ell_algebraMap _ F⟩⟩
  have hq : (q : LA) = ∑ b : Fin (rankK (c+1)),
      polyToL ℂ N ((originalHomData% originalPointHFiniteMatrix) C E σ k c b a) *
        (Finsupp.single (inverseOpenExponent {i}) ((-1:ℂ)^e) : LA) := by
    change toLaurentAlg
      ((originalHomData% originalPointCartierTotalPrimitive) C E σ k (c:ℤ) a {i}) = _
    rw [originalHomData% originalPointCartierTotalPrimitive,
      dif_pos (by simp [a.isLt])]
    simp only [Int.toNat_natCast,Finset.sum_apply]
    change (∑ b : Fin (rankK (c+1)),
      polyToL ℂ N ((originalHomData% originalPointHFiniteMatrix) C E σ k c b a) *
        toLaurentAlg ((originalHomData% originalPointLaurentAmb) C E σ k
          ((c:ℤ)+1) b {i})) = _
    apply Finset.sum_congr rfl
    intro b hb
    rw [show (c:ℤ)+1 = ((c+1:ℕ):ℤ) by omega,
      originalTopLaurentBasis C E σ k (c+1) C.codimension_add_one b]
    rfl
  have hXi : Xi * q = Fᵢ := by
    apply Subtype.ext
    change polyToL ℂ N (MvPolynomial.X i) * (q:LA) = polyToL ℂ N F
    rw [hq,Finset.mul_sum]
    simp only [F,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mul_left_comm,originalSingletonXi_cancel]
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
  rw [hd,originalAffineH_top_sum]
  simp [F,originalHomData% originalPointAffineDehom]


/-- The actual κ term on the original basechanged unit basis. -/
private theorem originalAffineKappa_top_sum (a : Fin (rankP N)) :
    (originalHomData% originalPointAffineTopHom) C E σ k
      ((originalHomData% originalPointAffineKappaTerm) C E σ k N
        ((originalHomData% originalPointAffineBaseChangedBasis) C E σ k N a)) =
    ∑ b : Fin (rankK N),
      d₀ ((originalHomData% originalPointKappaFiniteMatrix) C E σ k N b a) * (-1:T)^e := by
  rw [originalHomData% originalPointAffineKappaTerm_basis]
  have hr := congrArg ((originalHomData% originalPointTermMap) d₀ N N)
    ((originalHomPoint% pointCoordinates_reconstruct) N N N
      ((originalHomData% originalPointKappaColumn) C E σ k N a))
  simp only [map_sum,originalHomData% originalPointTermMap_smul,
    ← originalHomData% originalPointRecursiveBasis_polynomial,
    originalHomData% originalPointTermMap_basis] at hr
  have ht := congrArg ((originalHomData% originalPointAffineTopHom) C E σ k) hr
  simp only [map_sum,map_smul,smul_eq_mul,originalRecursiveTopBasis,
    originalHomData% originalPointAffineTopHom_generator] at ht
  simpa only [originalHomData% originalPointAffineKappaColumn,
    originalHomData% originalPointKappaFiniteMatrix,Equiv.sum_comp] using ht.symm

/-- Unit companion: the actual κ-transpose Laurent cochain has exactly the
original affine κ coefficient. This is not an Ext or trace normalization. -/
theorem originalCartierUnitDualSingletonCoefficient_kappa
    (a : Fin (rankP N)) :
    originalCartierUnitDualSingletonCoefficient C E σ k N
      ((originalHomData% originalPointCurveTotalRepresentative) C E σ k) a =
    (originalHomData% originalPointAffineTopHom) C E σ k
      ((originalHomData% originalPointAffineKappaTerm) C E σ k N
        ((originalHomData% originalPointAffineBaseChangedBasis) C E σ k N a)) := by
  let q : Aᵢ := originalUnitSingletonRange C E σ k N
    ((originalHomData% originalPointCurveTotalRepresentative) C E σ k) a
  let F : PolyC := ∑ b : Fin (rankK N),
    (originalHomData% originalPointKappaFiniteMatrix) C E σ k N b a *
      MvPolynomial.C ((-1:ℂ)^e)
  let Xi : Aᵢ := ⟨polyToL ℂ N (MvPolynomial.X i),
    ⟨algebraMap _ _ (MvPolynomial.X i),ell_algebraMap _ _⟩⟩
  let Fᵢ : Aᵢ := ⟨polyToL ℂ N F,⟨algebraMap _ _ F,ell_algebraMap _ F⟩⟩
  have hq : (q : LA) = ∑ b : Fin (rankK N),
      polyToL ℂ N ((originalHomData% originalPointKappaFiniteMatrix) C E σ k N b a) *
        (Finsupp.single (inverseOpenExponent {i}) ((-1:ℂ)^e) : LA) := by
    change toLaurentAlg
      ((((originalHomData% originalPointKappaPolyHom) C E σ k).dual.columnMap
        ((originalHomData% originalPointLaurentAmb) C E σ k)) (N:ℤ) a {i}) = _
    rw [PolyDataHom.columnMap_apply,if_pos (by
      simpa only [PolyData.dual_rank,originalHomData% originalPointPolyData,
        s3bRank_nat] using a.isLt)]
    have hrank : ((originalHomData% originalPointEquationPolyData) C E σ k).dual.rank
        (N:ℤ) = rankK N := by
      simp [PolyData.dual_rank,originalHomData% originalPointEquationPolyData]
    simp only [hrank,Finset.sum_apply]
    change (∑ b ∈ Finset.range (rankK N),
      toLaurentAlg (((originalHomData% originalPointKappaPolyHom) C E σ k).dual.mat
        (N:ℤ) a b) *
      toLaurentAlg ((originalHomData% originalPointLaurentAmb) C E σ k (N:ℤ) b {i})) = _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro b hb
    have hmat : ((originalHomData% originalPointKappaPolyHom) C E σ k).dual.mat
        (N:ℤ) a b =
        polyToL ℂ N ((originalHomData% originalPointKappaFiniteMatrix) C E σ k N b a) := by
      simp [PolyDataHom.dual,originalHomData% originalPointKappaPolyHom,
        originalHomData% originalPointPolynomialEmbedding,b.isLt,a.isLt]
    rw [hmat,originalTopLaurentBasis C E σ k N rfl b]
    rfl
  have hXi : Xi * q = Fᵢ := by
    apply Subtype.ext
    change polyToL ℂ N (MvPolynomial.X i) * (q:LA) = polyToL ℂ N F
    rw [hq,Finset.mul_sum]
    simp only [F,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mul_left_comm,originalSingletonXi_cancel]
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
  rw [hd,originalAffineKappa_top_sum]
  simp [F,originalHomData% originalPointAffineDehom]

end ArithCoh.Faltings.RRPointOriginalApplication
