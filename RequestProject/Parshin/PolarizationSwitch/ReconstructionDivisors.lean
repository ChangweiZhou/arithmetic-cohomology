import RequestProject.Parshin.PolarizationSwitch.ReconstructionSquareClass
import Mathlib.FieldTheory.Separable

/-! Integer Bezout certificates for the explicit branch divisors. Rational
and complex polynomial assertions are checked by the Lean kernel; the attached
resultant factorizations and the HSS identification are independently checked
by the exact Python checker. No exceptional-place stable model is inferred. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
open Polynomial
noncomputable section
namespace ArithCoh.Parshin.PolarizationSwitch.ReconstructionDivisors

def r0Poly : ℚ[X] :=
  91*X^16 -316*X^15 -6198*X^14 -252*X^13 -4378*X^12 +27000*X^11 +7544*X^10 -3600*X^9 +184608*X^8 +103840*X^7 +301856*X^6 -472704*X^5 +18912*X^4 -229888*X^3 +450432*X^2 -105472*X -39936

def sourcePoly : ℚ[X] :=
  17*X^12 +88*X^11 -352*X^10 +880*X^9 +2244*X^8 +2112*X^7 +4224*X^5 -8976*X^4 +7040*X^3 +5632*X^2 +2816*X -1088

def r0Deriv : ℚ[X] :=
  1456*X^15 -4740*X^14 -86772*X^13 -3276*X^12 -52536*X^11 +297000*X^10 +75440*X^9 -32400*X^8 +1476864*X^7 +726880*X^6 +1811136*X^5 -2363520*X^4 +75648*X^3 -689664*X^2 +900864*X -105472

def sourceDeriv : ℚ[X] :=
  204*X^11 +968*X^10 -3520*X^9 +7920*X^8 +17952*X^7 +14784*X^6 +21120*X^4 -35904*X^3 +21120*X^2 +11264*X +2816

def b0Poly : ℚ[X] :=
  7*X^10 +50*X^9 +12*X^8 -80*X^7 -374*X^6 -324*X^5 +428*X^4 +176*X^3 +528*X^2 -1024*X +384

def plusReal : ℚ[X] :=
  6205*X^10 -29056*X^9 -232206*X^8 -893840*X^7 -147800*X^6 +1563840*X^5 +1851536*X^4 -2378176*X^3 +3408*X^2 +485120*X -167904

def plusImag : ℚ[X] :=
  -58638*X^9 -9168*X^8 +814560*X^7 +723120*X^6 -1314480*X^5 -392352*X^4 +227712*X^3 -424896*X^2 +1163040*X -477312

def plusNorm : ℚ[X] :=
  38502025*X^20 -360584960*X^19 +1400989720*X^18 +3476587040*X^17 +8583972180*X^16 +343365836800*X^15 +1604095552640*X^14 +649008450560*X^13 -5133487440480*X^12 -5156536483840*X^11 +7520628378880*X^10 +6975619302400*X^9 -3955981567360*X^8 -6796356157440*X^7 +3872650700800*X^6 +1403758837760*X^5 -1844388893440*X^4 -403804323840*X^3 +1992474941440*X^2 -1273173073920*X +256018498560

theorem r0_matches_factorization : r0Poly = Reconstruction.R0 (X : ℚ[X]) := by
  unfold r0Poly Reconstruction.R0 Reconstruction.cuspP Reconstruction.cuspH
    Reconstruction.v2 Reconstruction.v3 Reconstruction.v4
  ring
theorem r0_degree : r0Poly.natDegree=16 := by unfold r0Poly; compute_degree <;> norm_num
theorem source_degree : sourcePoly.natDegree=12 := by unfold sourcePoly; compute_degree <;> norm_num
theorem r0_derivative : r0Poly.derivative=r0Deriv := by
  unfold r0Poly r0Deriv
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  <;> try simp only [C_ofNat, C_1, C_0]
  <;> ring
theorem source_derivative : sourcePoly.derivative=sourceDeriv := by
  unfold sourcePoly sourceDeriv
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  <;> try simp only [C_ofNat, C_1, C_0]
  <;> ring

def r0_simpleA : ℚ[X] := -46443020510192490776117121927968*X^14 +120740336357558911753406560078184*X^13 +2845732511016410579914621718961580*X^12 +1974832007273612254011773100488372*X^11 +3041581380232588305608309475913420*X^10 -7466764617556056080420008962666088*X^9 -7015389981542787871464333053010912*X^8 -4076726079621518502078998921758560*X^7 -49746774707338757694276324652965360*X^6 -56398462874897065334093099012903456*X^5 -96005346752553585501454431922402432*X^4 +12760329857820908376342427206125824*X^3 -761472337866756509538442904377216*X^2 +26022665906217475627789791768568192*X -12030749113994980569764803290906112
def r0_simpleB : ℚ[X] := 2902688781887030673507320120498*X^15 -8176250181053683147244718492577*X^14 -202984112782947003437425006393754*X^13 -141427433006338202163270471801772*X^12 -237486999762599210948441328407476*X^11 +704711414593238916127907258776966*X^10 +681637316028346113239044765723092*X^9 +373525169306046669392684596064508*X^8 +6130723005609710278281698078123424*X^7 +7391918788813366669676834866978520*X^6 +14624654256308607738199286350874864*X^5 -5493025180254894837286246438464272*X^4 -2110641980460757215451579532917312*X^3 -9412745948452437036570840124219072*X^2 +8492283156636425029112133902553088*X +739325918425177981013443514605056
theorem r0_simple_certificate : r0_simpleA*r0Poly+r0_simpleB*r0Deriv = 402481813348363172020677269853202022400 := by
  unfold r0_simpleA r0_simpleB r0Poly r0Deriv
  ring
theorem r0_simple : IsCoprime r0Poly r0Deriv := by
  refine ⟨C (1/(402481813348363172020677269853202022400 : ℚ))*r0_simpleA, C (1/(402481813348363172020677269853202022400 : ℚ))*r0_simpleB, ?_⟩
  calc
    _ = C (1/(402481813348363172020677269853202022400 : ℚ))*(r0_simpleA*r0Poly+r0_simpleB*r0Deriv) := by ring
    _ = 1 := by
      rw [r0_simple_certificate]
      have hc : (402481813348363172020677269853202022400 : ℚ[X]) = C (402481813348363172020677269853202022400 : ℚ) := rfl
      rw [hc, ← C_mul]
      norm_num

def source_simpleA : ℚ[X] := -2355639000*X^10 -12051136460*X^9 +36690524244*X^8 -75767457216*X^7 -245759038272*X^6 -235291845888*X^5 -57618177936*X^4 -255062121600*X^3 +309611389824*X^2 -66713080896*X -279567708800
def source_simpleB : ℚ[X] := 196303250*X^11 +1088941205*X^10 -3703585677*X^9 +8596397854*X^8 +30123399152*X^7 +32687544736*X^6 +8181618368*X^5 +49912092736*X^4 -83306383072*X^3 +38397576624*X^2 +108806178256*X +36246505504
theorem source_simple_certificate : source_simpleA*sourcePoly+source_simpleB*sourceDeriv = 406239826673664 := by
  unfold source_simpleA source_simpleB sourcePoly sourceDeriv
  ring
theorem source_simple : IsCoprime sourcePoly sourceDeriv := by
  refine ⟨C (1/(406239826673664 : ℚ))*source_simpleA, C (1/(406239826673664 : ℚ))*source_simpleB, ?_⟩
  calc
    _ = C (1/(406239826673664 : ℚ))*(source_simpleA*sourcePoly+source_simpleB*sourceDeriv) := by ring
    _ = 1 := by
      rw [source_simple_certificate]
      have hc : (406239826673664 : ℚ[X]) = C (406239826673664 : ℚ) := rfl
      rw [hc, ← C_mul]
      norm_num

def branch_disjointA : ℚ[X] := -1806796984583926885*X^11 -9559119351279491098*X^10 +36144902975375237202*X^9 -90259419351736356488*X^8 -244899532212024400816*X^7 -262338233400762612032*X^6 -51171220742086147936*X^5 -468344742904141099520*X^4 +909276243597256362512*X^3 -683181801298534713696*X^2 -568052137552159251872*X -453470284833445156736
def branch_disjointB : ℚ[X] := 9671677976302196855*X^15 -32480920475098854646*X^14 -661508467455739535516*X^13 -105820798140853114504*X^12 -540461846251175984506*X^11 +2823448828106605577668*X^10 +1090297046635767682188*X^9 +31322394838014820032*X^8 +19645844222931126793368*X^7 +13168377750436058466992*X^6 +35484247577161182374192*X^5 -45705401966159317492352*X^4 -735071481494564459968*X^3 -30291089985703989774592*X^2 +45098552495906475146752*X -7616094791083066226688
theorem branch_disjoint_certificate : branch_disjointA*r0Poly+branch_disjointB*sourcePoly = 26396100427806841834045440 := by
  unfold branch_disjointA branch_disjointB r0Poly sourcePoly
  ring
theorem branch_disjoint : IsCoprime r0Poly sourcePoly := by
  refine ⟨C (1/(26396100427806841834045440 : ℚ))*branch_disjointA, C (1/(26396100427806841834045440 : ℚ))*branch_disjointB, ?_⟩
  calc
    _ = C (1/(26396100427806841834045440 : ℚ))*(branch_disjointA*r0Poly+branch_disjointB*sourcePoly) := by ring
    _ = 1 := by
      rw [branch_disjoint_certificate]
      have hc : (26396100427806841834045440 : ℚ[X]) = C (26396100427806841834045440 : ℚ) := rfl
      rw [hc, ← C_mul]
      norm_num

def b0_norm_disjointA : ℚ[X] := 73563624507184557618865086775*X^19 -641257294396197700577598257385*X^18 +2261410675975993907671011263380*X^17 +8105759687967345912095126084590*X^16 +21664944385615880026555226552240*X^15 +670139568339988509992566441237520*X^14 +3499440424858660427388967770600960*X^13 +3512011331315543279713325443878560*X^12 -7512692736678119884328162412568160*X^11 -14694894061655722796058313497605600*X^10 +4821679185606556731441149303498880*X^9 +16366642028092988222325557491001920*X^8 +3020083518768840741993829222224640*X^7 -10961995975137812903521896745941760*X^6 +356096222326400921319980689356800*X^5 +2900962383497746524402196776829440*X^4 -1654754961281117329847469884381440*X^3 -1841295566633568430028596522492160*X^2 +2606323673662490669521847084467200*X -757404038630348877949207088325120
def b0_norm_disjointB : ℚ[X] := -13374500991838530657337*X^9 -104202936592241599771303*X^8 -90547103156487878995478*X^7 +93612273203688874859050*X^6 +774513823964697569017570*X^5 +1121209837093695190655690*X^4 -87028490086837470524824*X^3 -384890051555453789542936*X^2 -1254259202648661591204224*X +1143046847429750387681472
theorem b0_norm_disjoint_certificate : b0_norm_disjointA*b0Poly+b0_norm_disjointB*plusNorm = 1797986828652120197292859053834240 := by
  unfold b0_norm_disjointA b0_norm_disjointB b0Poly plusNorm
  ring
theorem b0_norm_disjoint : IsCoprime b0Poly plusNorm := by
  refine ⟨C (1/(1797986828652120197292859053834240 : ℚ))*b0_norm_disjointA, C (1/(1797986828652120197292859053834240 : ℚ))*b0_norm_disjointB, ?_⟩
  calc
    _ = C (1/(1797986828652120197292859053834240 : ℚ))*(b0_norm_disjointA*b0Poly+b0_norm_disjointB*plusNorm) := by ring
    _ = 1 := by
      rw [b0_norm_disjoint_certificate]
      have hc : (1797986828652120197292859053834240 : ℚ[X]) = C (1797986828652120197292859053834240 : ℚ) := rfl
      rw [hc, ← C_mul]
      norm_num

def plus_real_imag_disjointA : ℚ[X] := 647825953670796498654*X^8 +525718513576741398852*X^7 -8638033900120950377340*X^6 -13626378235809234694752*X^5 +5387672603070562890168*X^4 +7409119820443541841552*X^3 +2184059749111609698576*X^2 +6195699612613077103104*X -8572953360049856967936
def plus_real_imag_disjointB : ℚ[X] := 68552134154085955765*X^9 -276094571763014474018*X^8 -2744505089674642622824*X^7 -11679376172578001173180*X^6 -9358138390226177543296*X^5 +10805821911622362220264*X^4 +27106122645016564454176*X^3 -8516857402151784025712*X^2 -4830256770393118827088*X +2488009322287876923072
theorem plus_real_imag_disjoint_certificate : plus_real_imag_disjointA*plusReal+plus_real_imag_disjointB*plusImag = 251876455325940074438983680 := by
  unfold plus_real_imag_disjointA plus_real_imag_disjointB plusReal plusImag
  ring
theorem plus_real_imag_disjoint : IsCoprime plusReal plusImag := by
  refine ⟨C (1/(251876455325940074438983680 : ℚ))*plus_real_imag_disjointA, C (1/(251876455325940074438983680 : ℚ))*plus_real_imag_disjointB, ?_⟩
  calc
    _ = C (1/(251876455325940074438983680 : ℚ))*(plus_real_imag_disjointA*plusReal+plus_real_imag_disjointB*plusImag) := by ring
    _ = 1 := by
      rw [plus_real_imag_disjoint_certificate]
      have hc : (251876455325940074438983680 : ℚ[X]) = C (251876455325940074438983680 : ℚ) := rfl
      rw [hc, ← C_mul]
      norm_num

def plusRealValue {K : Type*} [CommRing K] (q : K) : K := 6205*q^10 -29056*q^9 -232206*q^8 -893840*q^7 -147800*q^6 +1563840*q^5 +1851536*q^4 -2378176*q^3 +3408*q^2 +485120*q -167904
def plusImagValue {K : Type*} [CommRing K] (q : K) : K := -58638*q^9 -9168*q^8 +814560*q^7 +723120*q^6 -1314480*q^5 -392352*q^4 +227712*q^3 -424896*q^2 +1163040*q -477312
def primitivePlus {K : Type*} [CommRing K] (q i : K) : K :=
  (5*q-1-3*i)*(q^2-(2+6*i)*q+6*i)*
    (17*q^2+(6+10*i)*q-8-2*i)*(73*q^2+(158+114*i)*q-176-66*i)*
    (q^3-(5+5*i)*q^2-(16+10*i)*q-10-14*i)

theorem primitive_plus_components {K : Type*} [CommRing K] (q i : K) (hi : i^2 = -1) :
    primitivePlus q i = plusRealValue q+i*plusImagValue q := by
  unfold primitivePlus plusRealValue plusImagValue
  linear_combination (78059*q^8 +310434*q^7*i +1048952*q^7 -31500*q^6*i^2 +114618*q^6*i +757986*q^6 -102600*q^5*i^3 -478584*q^5*i^2 -780912*q^5*i -1647164*q^5 -22680*q^4*i^3 -107316*q^4*i^2 -1048452*q^4*i -2420504*q^4 -14040*q^3*i^3 +460656*q^3*i^2 +1597488*q^3*i +2413104*q^3 +339336*q^2*i^3 +1072728*q^2*i^2 +969552*q^2*i +152816*q^2 -233280*q*i^3 -1206000*q*i^2 -1815456*q*i -513280*q +33264*i^3 +256608*i^2 +561792*i +167904)*hi

theorem r0_squarefree : Squarefree r0Poly := by
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def, r0_derivative]
  exact r0_simple
theorem source_squarefree : Squarefree sourcePoly := by
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def, source_derivative]
  exact source_simple
theorem disjoint_branch_sets (x : ℂ) :
    aeval x r0Poly ≠ 0 ∨ aeval x sourcePoly ≠ 0 :=
  Polynomial.aeval_ne_zero_of_isCoprime branch_disjoint x

def toComplex : ℚ[X] →+* ℂ[X] := Polynomial.mapRingHom (algebraMap ℚ ℂ)
def B0 : ℂ[X] := toComplex b0Poly
def Bplus : ℂ[X] := toComplex plusReal+C Complex.I*toComplex plusImag
def Bminus : ℂ[X] := toComplex plusReal-C Complex.I*toComplex plusImag

theorem b0_matches_factorization : b0Poly =
    (X-2)*Reconstruction.v2 X*Reconstruction.v3 X*Reconstruction.v4 X := by
  unfold b0Poly Reconstruction.v2 Reconstruction.v3 Reconstruction.v4
  ring

theorem norm_polynomial : plusNorm=plusReal^2+plusImag^2 := by
  unfold plusNorm plusReal plusImag
  ring
theorem imaginary_constant_sq : (C Complex.I : ℂ[X])^2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]
theorem plus_matches_factorization : Bplus=primitivePlus X (C Complex.I) := by
  rw [primitive_plus_components _ _ imaginary_constant_sq]
  unfold Bplus plusRealValue plusImagValue plusReal plusImag
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_neg]
  simp only [toComplex, Polynomial.coe_mapRingHom, Polynomial.map_X]
theorem minus_matches_factorization : Bminus=primitivePlus X (-C Complex.I) := by
  have hi : (-C Complex.I : ℂ[X])^2 = -1 := by simpa using imaginary_constant_sq
  rw [primitive_plus_components _ _ hi]
  unfold Bminus plusRealValue plusImagValue plusReal plusImag
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_neg]
  simp only [toComplex, Polynomial.coe_mapRingHom, Polynomial.map_X]
  ring
theorem plus_times_minus : Bplus*Bminus=toComplex plusNorm := by
  unfold Bplus Bminus
  rw [Reconstruction.square_norm _ _ _ imaginary_constant_sq, norm_polynomial,
    map_add, map_pow, map_pow]

theorem old_plus_coprime : IsCoprime B0 Bplus := by
  have h := b0_norm_disjoint.map toComplex
  rw [← plus_times_minus] at h
  exact h.of_mul_right_left
theorem old_minus_coprime : IsCoprime B0 Bminus := by
  have h := b0_norm_disjoint.map toComplex
  rw [← plus_times_minus] at h
  exact h.of_mul_right_right
theorem plus_minus_coprime : IsCoprime Bplus Bminus := by
  obtain ⟨a,b,h⟩ := plus_real_imag_disjoint.map toComplex
  refine ⟨C (1/2 : ℂ)*(a-C Complex.I*b), C (1/2 : ℂ)*(a+C Complex.I*b), ?_⟩
  unfold Bplus Bminus
  have hc : (2 : ℂ[X])*C (1/2 : ℂ)=1 := by
    have h2 : (2 : ℂ[X]) = C (2 : ℂ) := rfl
    rw [h2, ← C_mul]
    norm_num
  linear_combination C (1/2 : ℂ)*2*h - C (1/2 : ℂ)*2*b*toComplex plusImag*imaginary_constant_sq + hc

theorem three_reconstruction_divisors_coprime :
    IsCoprime B0 Bplus ∧ IsCoprime B0 Bminus ∧ IsCoprime Bplus Bminus :=
  ⟨old_plus_coprime,old_minus_coprime,plus_minus_coprime⟩

/-- Constant conjugacy includes its exact square witness. These rational
component identities prove c_minus = (a+ib)^2 conjugate(c_plus). -/
theorem conjugate_constant_components :
    (14257333296/5061609123805 : ℚ) =
      ((145668/371293 : ℚ)^2-(-341525/371293 : ℚ)^2)*(-21053619504/5061609123805)+
      (2*(145668/371293 : ℚ)*(-341525/371293))*(436642272/5061609123805) ∧
    (15497548128/5061609123805 : ℚ) =
      (2*(145668/371293 : ℚ)*(-341525/371293))*(-21053619504/5061609123805)-
      ((145668/371293 : ℚ)^2-(-341525/371293 : ℚ)^2)*(436642272/5061609123805) := by norm_num

def plusConstant : ℂ := ((-21053619504/5061609123805 : ℚ) : ℂ)+
  ((436642272/5061609123805 : ℚ) : ℂ)*Complex.I
def minusConstant : ℂ := ((14257333296/5061609123805 : ℚ) : ℂ)+
  ((15497548128/5061609123805 : ℚ) : ℂ)*Complex.I
def conjugacySquare : ℂ := ((145668/371293 : ℚ) : ℂ)+
  ((-341525/371293 : ℚ) : ℂ)*Complex.I
theorem retained_constant_conjugacy : minusConstant=conjugacySquare^2*star plusConstant := by
  apply Complex.ext <;>
    norm_num [plusConstant,minusConstant,conjugacySquare,pow_two,Complex.mul_re,
      Complex.mul_im,Complex.add_re,Complex.add_im]

/-- Residues of the actual HSS scalar are certified in the independent
checker; this kernel certificate proves the order-one / unit consequences. -/
theorem prime89_residue_controls :
    5874%89=0 ∧ 1691%89=0 ∧ 5874%7921≠0 ∧ 1691%7921≠0 ∧
    4741%89≠0 ∧ 4999%89≠0 ∧ 4296%89≠0 ∧ 5147%89≠0 := by decide +kernel

end ArithCoh.Parshin.PolarizationSwitch.ReconstructionDivisors
