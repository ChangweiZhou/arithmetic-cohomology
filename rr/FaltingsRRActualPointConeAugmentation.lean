import FaltingsRRActualPointTotalAugmentation
import FaltingsRROriginalCartierConePairing

/-! SOURCE ONLY / UNCOMPILED. The SAME original κ/H and the SAME point K
resolution. The primal total uses (-1)^column d_Cech+d_hor, hence the raw
H has no extra totalization sign. The cone pairing is the prescribed minus
of its two raw summands. No local df/f identity is assumed or asserted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Laurent ArithCoh.CechSys
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.RRIndexedPointLaurent
open scoped Classical BigOperators
local macro "pointTotalData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "pointTotalCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    (`ArithCoh.Faltings.RRPointComparison ++ n.getId.eraseMacroScopes))
local macro "pointAugmentation%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPointTotalAugmentation
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
variable (k : ((letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E))))
local notation "N" => C.dimension
local notation "KP" => (pointTotalData% originalPointEquationPolyData) C E σ k
local notation "P" => (pointTotalData% originalPointPolyData) C σ
local notation "Q" => (pointTotalData% originalPointCommonPolyData) C E σ
local notation "i₀" => (pointTotalData% originalPointChart) C E σ k
local notation "a₀" => (pointTotalData% originalPointCoordinates) C E σ k
local notation "T" => totT ℂ N KP (allSlots KP) (allSlots_ok KP)
local notation "TP" => totT ℂ N P (allSlots P) (allSlots_ok P)
local notation "TQ" => totT ℂ N Q (allSlots Q) (allSlots_ok Q)
local notation "r" => (pointTotalData% originalPointCommonRightPolyHom) C E σ
local notation "κ" => (pointTotalData% originalPointKappaPolyHom) C E σ k
local notation "G" => totG ℂ N KP (allSlots KP) (allSlots_ok KP)
local notation "y" => (pointTotalData% originalPointLaurentTerm) C E σ k
local notation "dC" => (constSys (Fin (N+1)) ℂ).d


/-- The existing polynomial H, in the primal total direction.  Its source
column is exactly one to the right of its target column. -/
private def pointConeH :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Amb ℂ N →ₗ[ℂ] Amb ℂ N :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  LinearMap.pi fun j => LinearMap.pi fun b =>
    if hb : j ≤ -1 ∧ b < (pointTotalData% originalPointEquationRank) C ((-j-1).toNat+1) then
      ∑ a : Fin ((pointTotalData% originalCommonRank) C E (-j-1).toNat),
        (mulLin ℂ N ((pointTotalData% originalPointPolynomialEmbedding) C
          ((pointTotalData% originalPointHFiniteMatrix) C E σ k
            (-j-1).toNat ⟨b,hb.2⟩ a))).comp (ev ℂ N (j+1) a)
    else 0

private theorem pointConeH_apply (x : Amb ℂ N) (j : ℤ) (b : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointConeH C E σ k x j b =
      if hb : j ≤ -1 ∧ b < (pointTotalData% originalPointEquationRank) C ((-j-1).toNat+1) then
        ∑ a : Fin ((pointTotalData% originalCommonRank) C E (-j-1).toNat),
          mulCochain ((pointTotalData% originalPointPolynomialEmbedding) C
            ((pointTotalData% originalPointHFiniteMatrix) C E σ k
              (-j-1).toNat ⟨b,hb.2⟩ a)) (x (j+1) a)
      else 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold pointConeH
  simp only [LinearMap.pi_apply]
  split_ifs <;> simp only [LinearMap.sum_apply,LinearMap.comp_apply,
    mulLin_apply,ev_apply,LinearMap.zero_apply]

/-- The literal H coefficient has the degree required by O(-n-1), not the
opposite twist convention. -/
private theorem pointConeH_mem (s : ℤ) (x : (TQ).X (s+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointConeH C E σ k x.val ∈ (T).X s := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro j b
  constructor
  · intro hb
    rw [pointConeH_apply]
    split_ifs with h
    · have hj : j = -(((-j-1).toNat+1 : ℕ) : ℤ) := by omega
      apply sum_mem
      intro a ha
      apply mulCochain_mem
        ((pointTotalData% originalPointPolynomialEmbedding_support) C _ _
          ((pointTotalData% originalPointHFiniteMatrix_projected) C E σ k
            (-j-1).toNat ⟨b,h.2⟩ a))
        ?_
        ((x.property (j+1) a).1 (by
          simp only [allSlots,pointTotalData% originalPointCommonPolyData,
            commonTwistPolyData,commonTwistRank]
          simpa only [show -(j+1)=((-j-1).toNat:ℤ) by omega] using a.isLt))
      simp only [pointTotalData% originalPointEquationPolyData,
        pointTotalData% originalPointCommonPolyData,commonTwistPolyData,
        pointTotalData% originalCommonDegree]
      rw [commonTwistDeg_nat (𝓞 K) N
        (arithmeticSerrePushforward C₀ (immersionIdealSheaf E.ι) E.cartier)
        (arithmeticSerrePushforward C₀ (SheafOfModules.unit C.X.ringCatSheaf)
          (locallyRankOne_unit C.X))
        ((Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion E.ι))
        (-j-1).toNat (by omega)]
      omega
    · exact zero_mem _
  · intro hb
    rw [pointConeH_apply,dif_neg]
    rintro ⟨hj,hb'⟩
    apply hb
    simp only [allSlots,pointTotalData% originalPointEquationPolyData,
      if_pos (show j ≤ 0 by omega)]
    simpa only [show (-j).toNat=(-j-1).toNat+1 by omega] using hb'

/-- The required actual chain-homotopy equation, retaining both the original
homogeneous H equations and the alternating Cech-column differential. -/
private theorem pointConeH_d (s : ℤ) (x : (TQ).X (s+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (T).D s (pointConeH C E σ k x.val) +
      pointConeH C E σ k ((TQ).D (s+1) x.val) = (κ).columnMap ((r).columnMap x.val) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext j b I
  by_cases hb : allSlots KP j b
  · have hj : j ≤ 0 := by
      by_contra hn
      simp [allSlots,pointTotalData% originalPointEquationPolyData,hn] at hb
    obtain ⟨n,hn⟩ : ∃ n : ℕ, j=-(n:ℤ) := ⟨(-j).toNat,by omega⟩
    subst j
    have hb' : b < (pointTotalData% originalPointEquationRank) C n := by
      simpa [allSlots,pointTotalData% originalPointEquationPolyData] using hb
    have hm0 := fun a => congrArg ((pointTotalData% originalPointPolynomialEmbedding) C)
      ((pointTotalData% originalPointHFiniteMatrix_zero) C E σ k ⟨b,hb'⟩ a)
    have hms := fun n b a => congrArg ((pointTotalData% originalPointPolynomialEmbedding) C)
      ((pointTotalData% originalPointHFiniteMatrix_succ) C E σ k n b a)
    simp only [map_sum,map_mul,map_sub] at hm0 hms
    cases n with
    | zero =>
      simp only [totT,totCx,totD_apply,pointConeH_apply,
        PolyDataHom.columnMap_apply,Pi.add_apply]
      simp_rw [map_sum,d_mulCochain,mulCochain_sum',mulCochain_mulCochain]
      simp only [pointTotalData% originalPointKappaPolyHom,
        pointTotalData% originalPointCommonRightPolyHom,
        pointTotalData% originalPointEquationPolyData,
        pointTotalData% originalPointCommonPolyData,
        pointTotalData% originalPointPolyData,commonTwistRank_nat,s3bRank_nat]
      simp only [Int.toNat_zero,Int.neg_zero,zero_add,neg_zero,
        Finset.sum_apply,Pi.add_apply,Pi.zero_apply]
      simp_rw [← Finset.sum_mul,hm0]
      simp [pointTotalData% originalPointTwistPolynomial_laurent,
        pointTotalData% originalCommonRightPolynomial,
        pointTotalData% originalPointEquationMatrix,
        mul_comm,mul_left_comm,mul_assoc,Finset.sum_comm]
    | succ n =>
      have hsign : ((-(n+1:ℤ)).negOnePow:ℤ) =
          -((-(n:ℤ)).negOnePow:ℤ) := by
        have hs := Int.negOnePow_succ (-(n+1:ℤ))
        have he : -(n+1:ℤ)+1=-(n:ℤ) := by ring
        rw [he] at hs
        have hs' : ((-(n:ℤ)).negOnePow:ℤ) =
            -((-(n+1:ℤ)).negOnePow:ℤ) := congrArg (fun z : ℤˣ => (z:ℤ)) hs
        simpa only [neg_neg] using (congrArg Neg.neg hs').symm
      simp only [totT,totCx,totD_apply,pointConeH_apply,
        PolyDataHom.columnMap_apply,Pi.add_apply]
      simp_rw [map_sum,d_mulCochain,mulCochain_sum',mulCochain_mulCochain]
      simp only [pointTotalData% originalPointKappaPolyHom,
        pointTotalData% originalPointCommonRightPolyHom,
        pointTotalData% originalPointEquationPolyData,
        pointTotalData% originalPointCommonPolyData,
        pointTotalData% originalPointPolyData,commonTwistRank_nat,s3bRank_nat,
        Int.natCast_succ,Finset.sum_apply,Pi.add_apply,Pi.neg_apply]
      simp_rw [← Finset.sum_mul,hms n]
      simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
      simp [pointTotalData% originalPointTwistPolynomial_laurent,
        pointTotalData% originalCommonRightPolynomial,
        pointTotalData% originalCommonPolynomialMatrix,
        pointTotalData% originalPointEquationMatrix,hsign,
        mul_comm,mul_left_comm,mul_assoc,Finset.sum_comm,sub_eq_add_neg]
  · simp [totT,totCx,totD_apply,hb,pointConeH_apply,
      PolyDataHom.columnMap_apply,pointTotalData% originalPointEquationPolyData,
      allSlots] at *

private abbrev pointConeFirst (x : (originalCartierTotalPrimalCone C E σ).X 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (CochainComplex.mappingCone.fst (r).primalTotalMap).1.v 0 1 (by omega) x
private abbrev pointConeSecond (x : (originalCartierTotalPrimalCone C E σ).X 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (CochainComplex.mappingCone.snd (r).primalTotalMap).v 0 0 (by omega) x

/-- κ·snd+H·fst on the actual original Cartier cone, in degree zero. -/
def originalPointConeToKoszulZero
    (x : (originalCartierTotalPrimalCone C E σ).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (T).X 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((κ).primalTotalMap.f 0) (pointConeSecond C E σ x) +
    ⟨pointConeH C E σ k (pointConeFirst C E σ x).val,
      pointConeH_mem C E σ k 0 (pointConeFirst C E σ x)⟩

/-- The actual scalar-cone cycle maps to a genuine point-K cycle. -/
theorem originalPointConeToKoszulZero_closed
    (x : (originalCartierTotalPrimalCone C E σ).X 0)
    (hx : (originalCartierTotalPrimalCone C E σ).d 0 1 x=0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (T).D 0 (originalPointConeToKoszulZero C E σ k x).val=0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have ha : (TQ).complex.d 1 2 (pointConeFirst C E σ x)=0 := by
    have h := congrArg (fun z => z x)
      (CochainComplex.mappingCone.d_fst_v (r).primalTotalMap 0 1 2 rfl rfl)
    simpa only [ModuleCat.comp_apply,hx,map_zero,ModuleCat.neg_apply,
      neg_eq_zero] using h.symm
  have hb : (TP).complex.d 0 1 (pointConeSecond C E σ x) +
      (r).primalTotalMap.f 1 (pointConeFirst C E σ x)=0 := by
    have h := congrArg (fun z => z x)
      (CochainComplex.mappingCone.d_snd_v (r).primalTotalMap 0 1 rfl)
    simpa only [ModuleCat.comp_apply,hx,map_zero,ModuleCat.add_apply,
      add_comm] using h.symm
  have hh := pointConeH_d C E σ k 0 (pointConeFirst C E σ x)
  have ha' : (TQ).D 1 (pointConeFirst C E σ x).val=0 := congrArg Subtype.val ha
  rw [ha',map_zero,add_zero] at hh
  have hb' := congrArg Subtype.val hb
  change (TP).D 0 (pointConeSecond C E σ x).val +
    (r).columnMap (pointConeFirst C E σ x).val=0 at hb'
  change (T).D 0 (((κ).primalTotalMap.f 0 (pointConeSecond C E σ x)).val +
    pointConeH C E σ k (pointConeFirst C E σ x).val)=0
  rw [map_add,hh]
  change (T).D 0 ((κ).columnMap (pointConeSecond C E σ x).val) + _ = 0
  rw [← (κ).columnMap_D (fun j => j.negOnePow) 1]
  rw [← map_add,hb',map_zero]

/-- Scalar readback of this actual cone-to-point map. Its normalization is
fixed by the old Cartier augmentation, not by the trace. -/
def originalPointConeAugmentation
    (x : (originalCartierTotalPrimalCone C E σ).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalPointTotalAugmentation C E σ k (originalPointConeToKoszulZero C E σ k x)

private theorem pointConeH_neg (x : Amb ℂ N) (n : ℕ)
    (b : Fin ((pointTotalData% originalPointEquationRank) C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointConeH C E σ k x (-((n+1:ℕ):ℤ)) b =
      ∑ a : Fin ((pointTotalData% originalCommonRank) C E n),
        mulCochain ((pointTotalData% originalPointPolynomialEmbedding) C
          ((pointTotalData% originalPointHFiniteMatrix) C E σ k n b a))
          (x (-(n:ℤ)) a) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hn : (-(-((n+1:ℕ):ℤ))-1).toNat=n := by omega
  rw [pointConeH_apply]
  simp only [hn,dif_pos ⟨by omega,b.isLt⟩,
    show -((n+1:ℕ):ℤ)+1=-(n:ℤ) by omega]

private theorem pointConePrimitive_nat (n : ℕ)
    (a : Fin ((pointTotalData% originalCommonRank) C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((pointTotalData% originalPointCartierTotalPrimitive) C E σ k) (n:ℤ) a =
      ∑ b : Fin ((pointTotalData% originalPointEquationRank) C (n+1)),
        mulCochain ((pointTotalData% originalPointPolynomialEmbedding) C
          ((pointTotalData% originalPointHFiniteMatrix) C E σ k n b a))
          ((y).val ((n+1:ℕ):ℤ) b) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [pointTotalData% originalPointCartierTotalPrimitive,
    Int.toNat_natCast,dif_pos ⟨by omega,a.isLt⟩,
    pointTotalData% originalPointLaurentTerm,Int.natCast_succ]

/-- Matrix transpose for the actual degree-minus-one H. The total-pairing
Cech degree is unchanged: 1-j = -(j-1). -/
private theorem pointConeH_pairing (a : (TQ).X 1) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing Q ((N:ℤ)-1)
      ((pointTotalData% originalPointCartierTotalPrimitive) C E σ k) a.val =
    localTotPairing KP (N:ℤ) (y).val (pointConeH C E σ k a.val) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let L : ℤ → ℂ := fun j => ∑ l ∈ Finset.range ((Q).rank j),
    laurentPairing (1-j).toNat (a.val j l)
      (((pointTotalData% originalPointCartierTotalPrimitive) C E σ k) (-j) l)
  let R : ℤ → ℂ := fun j => ∑ b ∈ Finset.range ((KP).rank j),
    laurentPairing (-j).toNat (pointConeH C E σ k a.val j b) ((y).val (-j) b)
  have hLpos (j : ℤ) (hj : 0<j) : L j=0 := by
    simp [L,pointTotalData% originalPointCommonPolyData,commonTwistPolyData,
      commonTwistRank,show ¬j≤0 by omega]
  have hRzero : R 0=0 := by
    simp [R,pointConeH_apply]
  have hshift (j : ℤ) (hj : j≤0) : L j=R (j-1) := by
    obtain ⟨n,hn⟩ : ∃ n : ℕ,j=-(n:ℤ) := ⟨(-j).toNat,by omega⟩
    subst j
    have hi : (-(n:ℤ)-1)≤-1 := by omega
    have hi' : (-(-(n:ℤ)-1)-1).toNat=n := by omega
    simp only [L,R,pointTotalData% originalPointCommonPolyData,
      commonTwistPolyData,commonTwistRank_nat,
      pointTotalData% originalPointEquationPolyData,
      if_pos (show -(n:ℤ)-1≤0 by omega),
      show (-(-(n:ℤ)-1)).toNat=n+1 by omega]
    rw [Finset.sum_range,Finset.sum_range]
    rw [show -(n:ℤ)-1=-((n+1:ℕ):ℤ) by omega]
    simp_rw [neg_neg,pointConePrimitive_nat,pointConeH_neg]
    simp_rw [laurentPairing_sum_right,laurentPairing_sum_left]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro l hl
    simpa only [hi',show -(n:ℤ)-1+1=-(n:ℤ) by omega,
      show (1- -(n:ℤ)).toNat=(-(-(n:ℤ)-1)).toNat by congr 1; omega,
      show -(-(n:ℤ)-1)=((n+1:ℕ):ℤ) by omega] using
      (laurentPairing_mulCochain ((1+(n:ℤ)).toNat)
        ((pointTotalData% originalPointPolynomialEmbedding) C
          ((pointTotalData% originalPointHFiniteMatrix) C E σ k n b l))
        (a.val (-(n:ℤ)) l) ((y).val ((n+1:ℕ):ℤ) b)).symm
  change (∑ j ∈ Finset.Icc (-((N:ℤ)-1)) ((N:ℤ)-((N:ℤ)-1)), L j) =
    ∑ j ∈ Finset.Icc (-(N:ℤ)) ((N:ℤ)-(N:ℤ)),R j
  apply Finset.sum_bij_ne_zero (fun j _ _ => j-1)
  · intro j hj hne
    have hj0 : j≤0 := by
      by_contra hn
      exact hne (hLpos j (by omega))
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro i hi hni j hj hnj hij
    omega
  · intro j hj hne
    have hj0 : j≠0 := by intro hz; subst j; exact hne hRzero
    have hjneg : j≤-1 := by simp only [Finset.mem_Icc] at hj; omega
    refine ⟨j+1,?_,?_,by omega⟩
    · simp only [Finset.mem_Icc] at hj ⊢
      omega
    · rw [hshift (j+1) (by omega)]
      simpa only [add_sub_cancel_right] using hne
  · intro j hj hne
    exact hshift j (by
      by_contra hn
      exact hne (hLpos j (by omega)))

/-- The prescribed minus cone pairing is exactly minus the point-K trace
of κ·snd+H·fst. This is cochain-level equality for arbitrary cone input. -/
theorem originalPointCartierConePairing_toKoszul
    (x : (originalCartierTotalPrimalCone C E σ).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalConePairing C E σ
      ((pointTotalData% originalPointCartierConeTerm) C E σ k) x =
    -localTotPairing KP (N:ℤ) (y).val
      (originalPointConeToKoszulZero C E σ k x).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change -(localTotPairing P (N:ℤ)
      (((CochainComplex.mappingCone.fst (r).dualTotalMap).1.v
        ((N:ℤ)-1) N (by omega))
        ((pointTotalData% originalPointCartierConeTerm) C E σ k)).val
      (pointConeSecond C E σ x).val +
    localTotPairing Q ((N:ℤ)-1)
      (((CochainComplex.mappingCone.snd (r).dualTotalMap).v
        ((N:ℤ)-1) ((N:ℤ)-1) (by omega))
        ((pointTotalData% originalPointCartierConeTerm) C E σ k)).val
      (pointConeFirst C E σ x).val) = _
  rw [(pointTotalData% originalPointCartierConeTerm_fst),
    (pointTotalData% originalPointCartierConeTerm_snd)]
  change -(localTotPairing P (N:ℤ) ((κ).dual.columnMap (y).val)
      (pointConeSecond C E σ x).val +
    localTotPairing Q ((N:ℤ)-1)
      ((pointTotalData% originalPointCartierTotalPrimitive) C E σ k)
      (pointConeFirst C E σ x).val) = _
  rw [(κ).localTotPairing_naturality,pointConeH_pairing]
  change -(_+_) = -localTotPairing KP (N:ℤ) (y).val
    (((κ).primalTotalMap.f 0 (pointConeSecond C E σ x)).val +
      pointConeH C E σ k (pointConeFirst C E σ x).val)
  rw [map_add]
  rfl

/-- Arbitrary-cycle readback for the SAME original Cartier point term.
The sign here is precisely the fixed minus-first cone triangle, not the
additional still-to-be-attached local df/f frame sign. -/
theorem originalPointCartierConePairing_augmentation
    (x : (originalCartierTotalPrimalCone C E σ).X 0)
    (hx : (originalCartierTotalPrimalCone C E σ).d 0 1 x=0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalConePairing C E σ
      ((pointTotalData% originalPointCartierConeTerm) C E σ k) x =
      -originalPointConeAugmentation C E σ k x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointCartierConePairing_toKoszul,
    originalPointTotalLaurentTrace_augmentation C E σ k
      (originalPointConeToKoszulZero C E σ k x)
      (originalPointConeToKoszulZero_closed C E σ k x hx)]
  rfl

/-- On the unchanged right cone inclusion, only κ survives. -/
theorem originalPointConeToKoszulZero_inr (b : (TP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointConeToKoszulZero C E σ k
      ((CochainComplex.mappingCone.inr (r).primalTotalMap).f 0 b) =
        (κ).primalTotalMap.f 0 b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalPointConeToKoszulZero,pointConeFirst,pointConeSecond,
    ← ModuleCat.comp_apply,CochainComplex.mappingCone.inr_f_fst_v,
    CochainComplex.mappingCone.inr_f_snd_v,ModuleCat.zero_apply,
    ModuleCat.id_apply,Submodule.coe_zero,map_zero]
  exact add_zero _


/-- H changes the resolution column by minus one, so it contributes NOTHING
at the actual K0 singleton. This does not require a cycle or a homotopy choice. -/
theorem originalPointConeAugmentation_right
    (x : (originalCartierTotalPrimalCone C E σ).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointConeAugmentation C E σ k x =
      originalPointTotalAugmentation C E σ k
        ((κ).primalTotalMap.f 0
          ((CochainComplex.mappingCone.snd (r).primalTotalMap).v 0 0 (by omega) x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalPointConeAugmentation originalPointConeToKoszulZero
  change (pointAugmentation% originalPointTotalLaurentEvaluation) C E σ k
    ⟨toLaurentAlg (((κ).columnMap (pointConeSecond C E σ x).val) 0 0 {i₀} +
        pointConeH C E σ k (pointConeFirst C E σ x).val 0 0 {i₀}),_⟩ = _
  have hzero : pointConeH C E σ k (pointConeFirst C E σ x).val 0 0 = 0 := by
    rw [pointConeH_apply,dif_neg (by omega)]
  simp only [hzero,Pi.zero_apply,add_zero]
  rfl

/-- Evaluate one ACTUAL original unit-resolution Laurent singleton at the
point. This is defined on its chart localization, not on the Laurent ring
with every variable inverted. Its twist may be negative; only Xi0 is a unit. -/
def originalPointPrimalSingletonValue (b : (TP).X 0)
    (a : Fin ((pointTotalData% originalRank) C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (pointAugmentation% originalPointTotalLaurentEvaluation) C E σ k
    ⟨toLaurentAlg (b.val 0 a {i₀}),
      (pointAugmentation% originalPointTotalLaurent_mem_range) C E σ k _
        (((b.property 0 a).1 (by
          simpa only [allSlots,pointTotalData% originalPointPolyData,s3bPolyData,
            s3bRank_nat] using a.isLt)).1 {i₀})⟩

private theorem pointZeroCoordinate (n : ℕ)
    (v : EquationTerm (MvPolynomial (Fin (N+1)) ℂ) n 0)
    (b : (pointTotalCoordinates% PointIndex) n 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (pointTotalCoordinates% pointCoordinates) N n 0 v b =
      equationZeroEquiv (MvPolynomial (Fin (N+1)) ℂ) n v := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction n with
  | zero => rfl
  | succ n ih => exact ih v b

private theorem pointKappaZeroCoefficient
    (a : Fin ((pointTotalData% originalRank) C 0))
    (b : Fin ((pointTotalData% originalPointEquationRank) C 0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (pointTotalData% originalPointKappaFiniteMatrix) C E σ k 0 b a =
      MvPolynomial.C ((pointTotalData% originalPointAlpha) C E σ k a) *
        MvPolynomial.X i₀ ^ (pointTotalData% originalDegree) C 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [pointTotalData% originalPointKappaFiniteMatrix,pointZeroCoordinate,
    pointTotalData% originalPointKappaColumn_zero,
    pointTotalData% originalPointKappaZero,LinearEquiv.apply_symm_apply]

/-- The literal degree-zero coefficient of κ is the original alpha. The
power of Xi0 is present before evaluation and becomes one at this point. -/
theorem originalPointKappaAugmentation_alpha (b : (TP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointTotalAugmentation C E σ k ((κ).primalTotalMap.f 0 b) =
      ∑ a : Fin ((pointTotalData% originalRank) C 0),
        (pointTotalData% originalPointAlpha) C E σ k a *
          originalPointPrimalSingletonValue C E σ k b a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let χ := (pointAugmentation% originalPointTotalLaurentEvaluation) C E σ k
  have hk (a : Fin ((pointTotalData% originalRank) C 0)) :
      χ ⟨polyToL ℂ N
        (MvPolynomial.C ((pointTotalData% originalPointAlpha) C E σ k a) *
          MvPolynomial.X i₀ ^ (pointTotalData% originalDegree) C 0),
        ⟨algebraMap _ _ _,ell_algebraMap _ _⟩⟩ =
        (pointTotalData% originalPointAlpha) C E σ k a := by
    rw [pointAugmentation% originalPointTotalLaurentEvaluation_polynomial]
    simp only [pointAugmentation% originalPointTotalHomogeneousEvaluation,
      map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X,
      RingHom.id_apply,pointTotalData% originalPointHomogeneousCoordinates,
      Fin.insertNth_apply_same,one_pow,mul_one]
  have hb0 : 0 < (KP).rank 0 := by
    rw [pointAugmentation% originalPointTotal_rank_zero]
    omega
  change χ ⟨toLaurentAlg (((κ).columnMap b.val) 0 0 {i₀}),_⟩ = _
  rw [PolyDataHom.columnMap_apply,if_pos hb0]
  simp only [Finset.sum_apply,pointTotalData% originalPointPolyData,
    s3bPolyData,s3bRank_nat,neg_zero,Int.toNat_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  change χ (∑ a : Fin ((pointTotalData% originalRank) C 0), _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hmat : (κ).mat 0 0 a =
      (pointTotalData% originalPointPolynomialEmbedding) C
        (MvPolynomial.C ((pointTotalData% originalPointAlpha) C E σ k a) *
          MvPolynomial.X i₀ ^ (pointTotalData% originalDegree) C 0) := by
    rw [pointTotalData% originalPointKappaPolyHom,dif_pos]
    · exact congrArg ((pointTotalData% originalPointPolynomialEmbedding) C)
        (pointKappaZeroCoefficient C E σ k a _)
    · exact ⟨le_rfl,by simpa only [pointTotalData% originalPointEquationPolyData,
        if_pos le_rfl,neg_zero,Int.toNat_zero] using hb0,a.isLt⟩
  rw [hmat]
  change χ (_ * _) = _
  rw [map_mul,hk]
  rfl

/-- The complete point augmentation keeps the ORIGINAL resolutionπ alpha
and its literal chart coefficients. H cannot change this augmentation. -/
theorem originalPointConeAugmentation_alpha
    (x : (originalCartierTotalPrimalCone C E σ).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointConeAugmentation C E σ k x =
      ∑ a : Fin ((pointTotalData% originalRank) C 0),
        (pointTotalData% originalPointAlpha) C E σ k a *
          originalPointPrimalSingletonValue C E σ k
            ((CochainComplex.mappingCone.snd (r).primalTotalMap).v 0 0 (by omega) x) a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointConeAugmentation_right,originalPointKappaAugmentation_alpha]

end ArithCoh.Faltings.RRPointOriginalApplication
