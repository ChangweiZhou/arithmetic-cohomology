import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row80
import RequestProject.Parshin.IntrinsicDescent.Local.Row80
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row80
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
abbrev u := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.u
abbrev v := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.v
abbrev delta := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.delta
abbrev cuspProduct := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.cuspProduct
def Bvalue : ℕ := 3595281586925356752718506858414859243056676866477501467279631189647052696155645816692804629391707398088163046694831431385509141643276973533778501111342001884260549588701908130966654232765996978831754388275715909723941537522134875751590974954038223646799401555390809053411623853058623052937660621208362743939357177239504470228279553417981662626012875579489836583234709279258582809956830081986004367990991712339893483795867070097193212726392340626126012506249754318265788441921339464807159999524601116746999432076460454234891015571369956636339255897158798747496695666266405610414084104963974809550617593905152524833743530653511172296033802671579696918596425773162896832968186827587424030593757216408604282626249333861764565188274610632580254612530312437923377756659826975423856423953241132231764045288841698087143520178135674021564417
def contactProduct : ℕ := 457
theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem unit_contact_order_457 : padicValNat 457 Bvalue=1 := Support.exact_padic_order 457 1 7867136951696623091287761178150676680649183515268055727088908511262697365767277498233708160594545728858124828653898099311836196155967119329931074641886218565121552710507457616994867030122531682345195597977496520183679513177538021338273468170761977345294095307200895084051693332732216746034268317742588061136448965513138884525775828048099918218846554878533559263095643937108496301874901711129112402606108779737184866074107374392107686491011686271610530648248915357255554577508401454720262581016632640584243833865340162439586467333413471851945855354833257653165636031217517747076770470380688861161088826925935502918475997053634950319548802344813341178547977621800649525094500716821496784669052989953182237694199855277384168902132627204770797839234819339000826601006185941846512962698558276218302068465736757302283413956533203548281 _ Local.Row80.prime (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_457 : 457 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 457 1 7867136951696623091287761178150676680649183515268055727088908511262697365767277498233708160594545728858124828653898099311836196155967119329931074641886218565121552710507457616994867030122531682345195597977496520183679513177538021338273468170761977345294095307200895084051693332732216746034268317742588061136448965513138884525775828048099918218846554878533559263095643937108496301874901711129112402606108779737184866074107374392107686491011686271610530648248915357255554577508401454720262581016632640584243833865340162439586467333413471851945855354833257653165636031217517747076770470380688861161088826925935502918475997053634950319548802344813341178547977621800649525094500716821496784669052989953182237694199855277384168902132627204770797839234819339000826601006185941846512962698558276218302068465736757302283413956533203548281 _ _ _ _ Local.Row80.prime (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([457]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact unit_contact_member_457
  have hp : (∏ p ∈ ([457]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([457]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.cusp_partial_log
theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hc := cusp_partial_log
  have hb := contact_partial_log
  linarith
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  · norm_num [u,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.u]
  · norm_num [v,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.v]
  · norm_num [delta,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.delta]
  · norm_num [cuspProduct,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.cuspProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  rw [← UnitSupport.fixed_log]
  apply UnitSupport.fixed_loss
  rw [← actual_Bvalue]
  exact CoefficientSupport.actual_support_loss u v delta.natAbs ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row80.actual_parameter.1
end ArithCoh.Parshin.IntrinsicDescent.Rows.Row80
