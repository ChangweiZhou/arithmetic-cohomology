module
public import RequestProject.Parshin.K4Pencil.Certificates
public import RequestProject.Parshin.K4Pencil.Congruence
set_option autoImplicit false
set_option maxRecDepth 10000
@[expose] public section
namespace ArithCoh.Parshin.K4Pencil
variable {K : Type*} [Field K]
theorem bad_factor_2 (hB : (B:K) ≠ 0) : (2:K) ≠ 0 := by
  have h : (B:K) = (2:K)*(507723420083359865994682982381069664867158849704727745:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_3 (hB : (B:K) ≠ 0) : (3:K) ≠ 0 := by
  have h : (B:K) = (3:K)*(338482280055573243996455321587379776578105899803151830:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_5 (hB : (B:K) ≠ 0) : (5:K) ≠ 0 := by
  have h : (B:K) = (5:K)*(203089368033343946397873192952427865946863539881891098:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_359 (hB : (B:K) ≠ 0) : (359:K) ≠ 0 := by
  have h : (B:K) = (359:K)*(2828542730269414295235002687359719581432639831224110:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_727 (hB : (B:K) ≠ 0) : (727:K) ≠ 0 := by
  have h : (B:K) = (727:K)*(1396763191426024390631865150979558912977053231649870:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_43 (hB : (B:K) ≠ 0) : (43:K) ≠ 0 := by
  have h : (B:K) = (43:K)*(23615042794574877488124789878189286738007388358359430:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_53 (hB : (B:K) ≠ 0) : (53:K) ≠ 0 := by
  have h : (B:K) = (53:K)*(19159374342768296829988037070983760938383352819046330:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_14593 (hB : (B:K) ≠ 0) : (14593:K) ≠ 0 := by
  have h : (B:K) = (14593:K)*(69584515875194938120288217964924232833160946988930:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_2450779 (hB : (B:K) ≠ 0) : (2450779:K) ≠ 0 := by
  have h : (B:K) = (2450779:K)*(414336355977719627918048083797902352572107766310:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_185142479719 (hB : (B:K) ≠ 0) : (185142479719:K) ≠ 0 := by
  have h : (B:K) = (185142479719:K)*(5484677755790643948198905589932854958545710:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem bad_factor_8594249235424298607373 (hB : (B:K) ≠ 0) : (8594249235424298607373:K) ≠ 0 := by
  have h : (B:K) = (8594249235424298607373:K)*(118154222940287705042401289189130:K) := by norm_num [B,T₀,R₀]
  intro hz
  rw [h,hz,zero_mul] at hB
  exact hB rfl
theorem denominator_constant_nonzero (hB : (B:K) ≠ 0) : (-32635484713973960126559682560:K) ≠ 0 := by
  have h2 := bad_factor_2 hB
  have h3 := bad_factor_3 hB
  have h5 := bad_factor_5 hB
  have h359 := bad_factor_359 hB
  have h727 := bad_factor_727 hB
  have h43 := bad_factor_43 hB
  have h53 := bad_factor_53 hB
  have h14593 := bad_factor_14593 hB
  have h2450779 := bad_factor_2450779 hB
  have h185142479719 := bad_factor_185142479719 hB
  have h8594249235424298607373 := bad_factor_8594249235424298607373 hB
  have heq : (-32635484713973960126559682560:K) = -(2^29*3^40*5) := by norm_num
  rw [heq]
  have h15 : (15:K) ≠ 0 := by
    rw [show (15:K) = 3*5 by norm_num]
    exact mul_ne_zero h3 h5
  have hT : (43*53*14593*2450779*185142479719:K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h43) (h53)) (h14593)) (h2450779)) (h185142479719)
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 29 h2) (pow_ne_zero 40 h3)) (h5))

theorem criticalDerivative_constant_nonzero (hB : (B:K) ≠ 0) : (-885268122536756390565694164001811347531751249717903633152635558230706900551691411652608:K) ≠ 0 := by
  have h2 := bad_factor_2 hB
  have h3 := bad_factor_3 hB
  have h5 := bad_factor_5 hB
  have h359 := bad_factor_359 hB
  have h727 := bad_factor_727 hB
  have h43 := bad_factor_43 hB
  have h53 := bad_factor_53 hB
  have h14593 := bad_factor_14593 hB
  have h2450779 := bad_factor_2450779 hB
  have h185142479719 := bad_factor_185142479719 hB
  have h8594249235424298607373 := bad_factor_8594249235424298607373 hB
  have heq : (-885268122536756390565694164001811347531751249717903633152635558230706900551691411652608:K) = -(2^81*3^73*359*(43*53*14593*2450779*185142479719)) := by norm_num
  rw [heq]
  have h15 : (15:K) ≠ 0 := by
    rw [show (15:K) = 3*5 by norm_num]
    exact mul_ne_zero h3 h5
  have hT : (43*53*14593*2450779*185142479719:K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h43) (h53)) (h14593)) (h2450779)) (h185142479719)
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 81 h2) (pow_ne_zero 73 h3)) (h359)) (hT))

theorem hessianNumerator_constant_nonzero (hB : (B:K) ≠ 0) : (140326241590474673033144603155447345326740969871387889779639435774304960269741282882812245958614322457196761473731264512:K) ≠ 0 := by
  have h2 := bad_factor_2 hB
  have h3 := bad_factor_3 hB
  have h5 := bad_factor_5 hB
  have h359 := bad_factor_359 hB
  have h727 := bad_factor_727 hB
  have h43 := bad_factor_43 hB
  have h53 := bad_factor_53 hB
  have h14593 := bad_factor_14593 hB
  have h2450779 := bad_factor_2450779 hB
  have h185142479719 := bad_factor_185142479719 hB
  have h8594249235424298607373 := bad_factor_8594249235424298607373 hB
  have heq : (140326241590474673033144603155447345326740969871387889779639435774304960269741282882812245958614322457196761473731264512:K) = 2^160*3^96*(43*53*14593*2450779*185142479719) := by norm_num
  rw [heq]
  have h15 : (15:K) ≠ 0 := by
    rw [show (15:K) = 3*5 by norm_num]
    exact mul_ne_zero h3 h5
  have hT : (43*53*14593*2450779*185142479719:K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h43) (h53)) (h14593)) (h2450779)) (h185142479719)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 160 h2) (pow_ne_zero 96 h3)) (hT)

theorem transversality_constant_nonzero (hB : (B:K) ≠ 0) : (488415536640:K) ≠ 0 := by
  have h2 := bad_factor_2 hB
  have h3 := bad_factor_3 hB
  have h5 := bad_factor_5 hB
  have h359 := bad_factor_359 hB
  have h727 := bad_factor_727 hB
  have h43 := bad_factor_43 hB
  have h53 := bad_factor_53 hB
  have h14593 := bad_factor_14593 hB
  have h2450779 := bad_factor_2450779 hB
  have h185142479719 := bad_factor_185142479719 hB
  have h8594249235424298607373 := bad_factor_8594249235424298607373 hB
  have heq : (488415536640:K) = 2^9*3^12*5*359 := by norm_num
  rw [heq]
  have h15 : (15:K) ≠ 0 := by
    rw [show (15:K) = 3*5 by norm_num]
    exact mul_ne_zero h3 h5
  have hT : (43*53*14593*2450779*185142479719:K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h43) (h53)) (h14593)) (h2450779)) (h185142479719)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 h2) (pow_ne_zero 12 h3)) (h5)) (h359)

theorem parameterDerivative_constant_nonzero (hB : (B:K) ≠ 0) : (-5831355801540764602703946374147176120122050503786914139826288970418647821268237446286405212253207578153752757411098499436831606873921520779678447029818436083871601531583037902541542386822072766102208656745365672177630945152663296555130145242060079722754084257259944060411882384909099894059848458151393037513976128701492197209634925386285585274626152494807378327127929445755572444670265843953340771712593319674502538525184362945553070840954022063274846768206970880:K) ≠ 0 := by
  have h2 := bad_factor_2 hB
  have h3 := bad_factor_3 hB
  have h5 := bad_factor_5 hB
  have h359 := bad_factor_359 hB
  have h727 := bad_factor_727 hB
  have h43 := bad_factor_43 hB
  have h53 := bad_factor_53 hB
  have h14593 := bad_factor_14593 hB
  have h2450779 := bad_factor_2450779 hB
  have h185142479719 := bad_factor_185142479719 hB
  have h8594249235424298607373 := bad_factor_8594249235424298607373 hB
  have heq : (-5831355801540764602703946374147176120122050503786914139826288970418647821268237446286405212253207578153752757411098499436831606873921520779678447029818436083871601531583037902541542386822072766102208656745365672177630945152663296555130145242060079722754084257259944060411882384909099894059848458151393037513976128701492197209634925386285585274626152494807378327127929445755572444670265843953340771712593319674502538525184362945553070840954022063274846768206970880:K) = -(15*2^900*3^132*359*727^2*(43*53*14593*2450779*185142479719)^3*8594249235424298607373^2) := by
    rw [show (900:ℕ) = 225*4 from rfl, pow_mul]
    norm_num
  rw [heq]
  have h15 : (15:K) ≠ 0 := by
    rw [show (15:K) = 3*5 by norm_num]
    exact mul_ne_zero h3 h5
  have hT : (43*53*14593*2450779*185142479719:K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h43) (h53)) (h14593)) (h2450779)) (h185142479719)
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h15) (pow_ne_zero 900 h2)) (pow_ne_zero 132 h3)) (h359)) (pow_ne_zero 2 h727)) (pow_ne_zero 3 hT)) (pow_ne_zero 2 h8594249235424298607373))

end ArithCoh.Parshin.K4Pencil
