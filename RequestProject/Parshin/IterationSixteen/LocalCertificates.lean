import RequestProject.Parshin.IterationSixteen.FixedParameter

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen
open IterationThirteen IterationFourteen IterationFifteen
variable {R : Type*} [CommRing R]

/-- Actual Hessian in the Y=1 chart, with variables X,Z. -/
def infinityHessian (t x z : R) : R :=
  (12*x^2-2*z+2*t)*(12*z^2-2*x)-(-2*x-1-2*z)^2

theorem actual_infinity_hessian (t x z : R) :
    (Polynomial.derivative (smoothingDx (Polynomial.C t) Polynomial.X 1
      (Polynomial.C z))).eval x=12*x^2-2*z+2*t ∧
    (Polynomial.derivative (smoothingDx (Polynomial.C t) (Polynomial.C x) 1
      Polynomial.X)).eval z= -2*x-1-2*z ∧
    (Polynomial.derivative (nodeDz (Polynomial.C x) 1 Polynomial.X)).eval z=12*z^2-2*x := by
  unfold smoothingDx nodeDx nodeDz
  simp [Polynomial.derivative_mul,Polynomial.derivative_pow]
  constructor
  · ring
  constructor <;> ring

def nodePrime : Fin 14 → ℕ := ![2,2,7,79,127,1297,1433,2029,2029,1241957,77878579,77878579,131159911,131159911]
def nodeInfinity : Fin 14 → Bool := ![false,false,false,true,true,false,false,false,false,false,false,false,false,false]
def nodeFirst : Fin 14 → ℤ := ![0,1,1,-1,-1,35,1,1587,1245,600910,76427772,51886683,88848881,40214276]
def nodeSecond : Fin 14 → ℤ := ![1,0,1,0,0,35,1,1245,1587,600910,51886683,76427772,40214276,88848881]
def nodeValueResidue : Fin 14 → ℕ := ![1,1,5,48,79,1230,7,822,822,1073325,10415868,10415868,51139611,51139611]
def nodeHessianResidue : Fin 14 → ℕ := ![1,1,5,15,15,97,75,639,639,519625,40306967,40306967,123732965,123732965]

def chartValue (i : Fin 14) (u v : R) : R :=
  if nodeInfinity i then smoothing (parameter:R) u 1 v
  else smoothing (parameter:R) u v 1

def chartDx (i : Fin 14) (u v : R) : R :=
  if nodeInfinity i then smoothingDx (parameter:R) u 1 v
  else smoothingDx (parameter:R) u v 1

def chartDy (i : Fin 14) (u v : R) : R :=
  if nodeInfinity i then nodeDz u 1 v
  else smoothingDy (parameter:R) u v 1

def chartHessian (i : Fin 14) (u v : R) : R :=
  if nodeInfinity i then infinityHessian (parameter:R) u v
  else smoothingHessianDet (parameter:R) u v

theorem node_primes_prime (i : Fin 14) : (nodePrime i).Prime := by
  fin_cases i <;> norm_num [nodePrime]

instance certifiedNodePrime (i : Fin 14) : Fact (nodePrime i).Prime :=
  ⟨node_primes_prime i⟩

/-- Exact evaluation of the actual local equation, its partials and Hessian
at every listed point. These are not assumed CAS or scheme assertions. -/
theorem node_modular_certificates (i : Fin 14) :
    chartValue i (nodeFirst i:ZMod (nodePrime i)) (nodeSecond i:ZMod (nodePrime i))=0 ∧
    chartDx i (nodeFirst i:ZMod (nodePrime i)) (nodeSecond i:ZMod (nodePrime i))=0 ∧
    chartDy i (nodeFirst i:ZMod (nodePrime i)) (nodeSecond i:ZMod (nodePrime i))=0 ∧
    chartHessian i (nodeFirst i:ZMod (nodePrime i)) (nodeSecond i:ZMod (nodePrime i))=
      (nodeHessianResidue i:ZMod (nodePrime i)) ∧
    (nodeHessianResidue i:ZMod (nodePrime i))≠0 := by
  fin_cases i <;> decide

theorem node_value_residues_coprime (i : Fin 14) : (nodeValueResidue i).Coprime (nodePrime i) := by
  fin_cases i <;> decide

def liftRemainder0 (u v : R) : R := (2)*v+(6)*v^2+(8)*v^3+(4)*v^4+(-1)*u+(-3)*u*v+(-2)*u*v^2+(10030)*u^2+(40122)*u^2*v+(40124)*u^2*v^2+(4)*u^4

theorem lift_identity0 (u v : R) :
    chartValue 0 ((0:R)+2*u) ((1:R)+2*v)=
      2*(1+2*liftRemainder0 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder0
  ring

def liftRemainder1 (u v : R) : R := (-1)*v+(10030)*v^2+(4)*v^4+(2)*u+(-3)*u*v+(40122)*u*v^2+(6)*u^2+(-2)*u^2*v+(40124)*u^2*v^2+(8)*u^3+(4)*u^4

theorem lift_identity1 (u v : R) :
    chartValue 1 ((1:R)+2*u) ((0:R)+2*v)=
      2*(1+2*liftRemainder1 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder1
  ring

def liftRemainder2 (u v : R) : R := (204)+(2866)*v+(10036)*v^2+(28)*v^3+(49)*v^4+(2866)*u+(40119)*u*v+(140427)*u*v^2+(10036)*u^2+(140427)*u^2*v+(491519)*u^2*v^2+(28)*u^3+(49)*u^4

theorem lift_identity2 (u v : R) :
    chartValue 2 ((1:R)+7*u) ((1:R)+7*v)=
      7*(5+7*liftRemainder2 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder2
  ring

def liftRemainder3 (u v : R) : R := (1)+(1)*v^2+(6241)*v^4+(-254)*u+(1)*u*v+(-79)*u*v^2+(10037)*u^2+(-79)*u^2*v+(-316)*u^3+(6241)*u^4

theorem lift_identity3 (u v : R) :
    chartValue 3 ((-1:R)+79*u) ((0:R)+79*v)=
      79*(48+79*liftRemainder3 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder3
  ring

def liftRemainder4 (u v : R) : R := (1)*v^2+(16129)*v^4+(-158)*u+(1)*u*v+(-127)*u*v^2+(10037)*u^2+(-127)*u^2*v+(-508)*u^3+(16129)*u^4

theorem lift_identity4 (u v : R) :
    chartValue 4 ((-1:R)+127*u) ((0:R)+127*v)=
      127*(79+127*liftRemainder4 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder4
  ring

def liftRemainder5 (u v : R) : R := (8949)+(663320)*v+(12295290)*v^2+(181580)*v^3+(1682209)*v^4+(663320)*u+(49151759)*u*v+(910713193)*u*v^2+(12295290)*u^2+(910713193)*u^2*v+(16874238479)*u^2*v^2+(181580)*u^3+(1682209)*u^4

theorem lift_identity5 (u v : R) :
    chartValue 5 ((35:R)+1297*u) ((35:R)+1297*v)=
      1297*(1230+1297*liftRemainder5 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder5
  ring

def liftRemainder6 (u v : R) : R := (14)*v+(10036)*v^2+(5732)*v^3+(2053489)*v^4+(14)*u+(40119)*u*v+(28747413)*u*v^2+(10036)*u^2+(28747413)*u^2*v+(20598548159)*u^2*v^2+(5732)*u^3+(2053489)*u^4

theorem lift_identity6 (u v : R) :
    chartValue 6 ((1:R)+1433*u) ((1:R)+1433*v)=
      1433*(7+1433*liftRemainder6 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder6
  ring

def liftRemainder7 (u v : R) : R := (9514141669)+(31007633856)*v+(25273064202)*v^2+(10104420)*v^3+(4116841)*v^4+(24330354378)*u+(79277595395)*u*v+(64600099397)*u*v^2+(15563410944)*u^2+(50678716481)*u^2*v+(41296032071)*u^2*v^2+(12880092)*u^3+(4116841)*u^4

theorem lift_identity7 (u v : R) :
    chartValue 7 ((1587:R)+2029*u) ((1245:R)+2029*v)=
      2029*(822+2029*liftRemainder7 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder7
  ring

def liftRemainder8 (u v : R) : R := (9514141669)+(24330354378)*v+(15563410944)*v^2+(12880092)*v^3+(4116841)*v^4+(31007633856)*u+(79277595395)*u*v+(50678716481)*u*v^2+(25273064202)*u^2+(64600099397)*u^2*v+(41296032071)*u^2*v^2+(10104420)*u^3+(4116841)*u^4

theorem lift_identity8 (u v : R) :
    chartValue 8 ((1245:R)+2029*u) ((1587:R)+2029*v)=
      2029*(822+2029*liftRemainder8 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder8
  ring

def liftRemainder9 (u v : R) : R := (848116316118524)+(3505762911933470)*v+(3624288715038790)*v^2+(2985217523480)*v^3+(1542457189849)*v^4+(3505762911933470)*u+(14488488632280759)*u*v+(14972358487771983)*u*v^2+(3624288715038790)*u^2+(14972358487771983)*u^2*v+(15472388071375319)*u^2*v^2+(2985217523480)*u^3+(1542457189849)*u^4

theorem lift_identity9 (u v : R) :
    chartValue 9 ((600910:R)+1241957*u) ((600910:R)+1241957*v)=
      1241957*(1073325+1241957*liftRemainder9 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder9
  ring

def liftRemainder10 (u v : R) : R := (26015745995834417566)+(78082628070848615976)*v+(58609274030319270666)*v^2+(16163444564253828)*v^3+(6065073067059241)*v^4+(53028220534933394916)*u+(159115075489846285313)*u*v+(119410754939170632677)*u*v^2+(27040785017425324380)*u^2+(81067756211937195755)*u^2*v+(60838747935671246471)*u^2*v^2+(23808345117983952)*u^3+(6065073067059241)*u^4

theorem lift_identity10 (u v : R) :
    chartValue 10 ((76427772:R)+77878579*u) ((51886683:R)+77878579*v)=
      77878579*(10415868+77878579*liftRemainder10 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder10
  ring

def liftRemainder11 (u v : R) : R := (26015745995834417566)+(53028220534933394916)*v+(27040785017425324380)*v^2+(23808345117983952)*v^3+(6065073067059241)*v^4+(78082628070848615976)*u+(159115075489846285313)*u*v+(81067756211937195755)*u*v^2+(58609274030319270666)*u^2+(119410754939170632677)*u^2*v+(60838747935671246471)*u^2*v^2+(16163444564253828)*u^3+(6065073067059241)*u^4

theorem lift_identity11 (u v : R) :
    chartValue 11 ((51886683:R)+77878579*u) ((76427772:R)+77878579*v)=
      77878579*(10415868+77878579*liftRemainder11 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder11
  ring

def liftRemainder12 (u v : R) : R := (7447775751939837645)+(48559592160069472562)*v+(79195657510701503166)*v^2+(21098003444357744)*v^3+(17202922253527921)*v^4+(21999259366255773752)*u+(143362788097178433029)*u*v+(233790737990174054731)*u*v^2+(16269377511751588146)*u^2+(105817036275045105121)*u^2*v+(172562513125138575551)*u^2*v^2+(46613645297638364)*u^3+(17202922253527921)*u^4

theorem lift_identity12 (u v : R) :
    chartValue 12 ((88848881:R)+131159911*u) ((40214276:R)+131159911*v)=
      131159911*(51139611+131159911*liftRemainder12 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder12
  ring

def liftRemainder13 (u v : R) : R := (7447775751939837645)+(21999259366255773752)*v+(16269377511751588146)*v^2+(46613645297638364)*v^3+(17202922253527921)*v^4+(48559592160069472562)*u+(143362788097178433029)*u*v+(105817036275045105121)*u*v^2+(79195657510701503166)*u^2+(233790737990174054731)*u^2*v+(172562513125138575551)*u^2*v^2+(21098003444357744)*u^3+(17202922253527921)*u^4

theorem lift_identity13 (u v : R) :
    chartValue 13 ((40214276:R)+131159911*u) ((88848881:R)+131159911*v)=
      131159911*(51139611+131159911*liftRemainder13 u v) := by
  dsimp [chartValue,nodeInfinity,parameter]
  unfold smoothing node liftRemainder13
  ring

def allLiftRemainders (i : Fin 14) (u v : R) : R :=
  ![liftRemainder0 u v,liftRemainder1 u v,liftRemainder2 u v,liftRemainder3 u v,
    liftRemainder4 u v,liftRemainder5 u v,liftRemainder6 u v,liftRemainder7 u v,
    liftRemainder8 u v,liftRemainder9 u v,liftRemainder10 u v,liftRemainder11 u v,
    liftRemainder12 u v,liftRemainder13 u v] i

/-- Every lift, not just the supplied integral point, has the certified
first-order constant. The equality holds in any commutative ring. -/
theorem all_lift_identity (i : Fin 14) (u v : R) :
    chartValue i ((nodeFirst i:R)+(nodePrime i:R)*u)
      ((nodeSecond i:R)+(nodePrime i:R)*v)=
    (nodePrime i:R)*((nodeValueResidue i:R)+(nodePrime i:R)*allLiftRemainders i u v) := by
  fin_cases i
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity0 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity1 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity2 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity3 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity4 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity5 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity6 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity7 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity8 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity9 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity10 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity11 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity12 u v
  · simpa [nodeFirst,nodeSecond,nodePrime,nodeValueResidue,allLiftRemainders] using lift_identity13 u v

end ArithCoh.Parshin.IterationSixteen
