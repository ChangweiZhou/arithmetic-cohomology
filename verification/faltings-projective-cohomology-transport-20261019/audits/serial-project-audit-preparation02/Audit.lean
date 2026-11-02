import RequestProject.PNCohomology.CechSystemExactnessCore
import RequestProject.PNCohomology.AffineBasicCechCore
import RequestProject.PNCohomology.CechSystemConeCore
import RequestProject.PNCohomology.LocalizingExactCore
import RequestProject.PNCohomology.AffineLocalizingCechCore
import RequestProject.PNCohomology.CechSystemPairCore
import RequestProject.PNCohomology.FlasqueCechGluingCore
import RequestProject.PNCohomology.SheafCechMapCore

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.CechSys.System.ExactAt
#print axioms ArithCoh.CechSys.System.ExactAt

#check @ArithCoh.CechSys.System.Supp
#print axioms ArithCoh.CechSys.System.Supp

#check @ArithCoh.CechSys.System.d_insert_max
#print axioms ArithCoh.CechSys.System.d_insert_max

#check @ArithCoh.AffineAcyclic.basicOpen_mul_prod
#print axioms ArithCoh.AffineAcyclic.basicOpen_mul_prod

#check @ArithCoh.AffineAcyclic.resL_refl
#print axioms ArithCoh.AffineAcyclic.resL_refl

#check @ArithCoh.AffineAcyclic.BasicAcyclic
#print axioms ArithCoh.AffineAcyclic.BasicAcyclic

#check @ArithCoh.AffineAcyclic.modSysModule
#print axioms ArithCoh.AffineAcyclic.modSysModule

#check @ArithCoh.AffineAcyclic.modSys
#print axioms ArithCoh.AffineAcyclic.modSys

#check @ArithCoh.CechSys.System.cone
#print axioms ArithCoh.CechSys.System.cone

#check @ArithCoh.CechSys.System.cone_add
#print axioms ArithCoh.CechSys.System.cone_add

#check @ArithCoh.CechSys.System.cone_smul
#print axioms ArithCoh.CechSys.System.cone_smul

#check @ArithCoh.CechSys.System.cone_zero
#print axioms ArithCoh.CechSys.System.cone_zero

#check @ArithCoh.CechSys.System.cone_identity
#print axioms ArithCoh.CechSys.System.cone_identity

#check @ArithCoh.CechSys.System.exactAt_of_localizing
#print axioms ArithCoh.CechSys.System.exactAt_of_localizing

#check @ArithCoh.AffineAcyclic.basicAcyclic_of_localizesOn
#print axioms ArithCoh.AffineAcyclic.basicAcyclic_of_localizesOn

#check @ArithCoh.CechSys.System.d_pair
#print axioms ArithCoh.CechSys.System.d_pair

#check @ArithCoh.SheafCech.glue0
#print axioms ArithCoh.SheafCech.glue0

#check @ArithCoh.SheafCech.mapCochain
#print axioms ArithCoh.SheafCech.mapCochain

#check @ArithCoh.SheafCech.mapCochain_add
#print axioms ArithCoh.SheafCech.mapCochain_add

#check @ArithCoh.SheafCech.mapCochain_sub
#print axioms ArithCoh.SheafCech.mapCochain_sub

#check @ArithCoh.SheafCech.mapCochain_zero
#print axioms ArithCoh.SheafCech.mapCochain_zero

#check @ArithCoh.SheafCech.d_mapCochain
#print axioms ArithCoh.SheafCech.d_mapCochain

#check @ArithCoh.SheafCech.Conc.mapCochain
#print axioms ArithCoh.SheafCech.Conc.mapCochain

