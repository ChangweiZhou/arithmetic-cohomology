import RequestProject.Parshin.SwitchLineThickness.OrbitData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
def wrong : Config := (fun i => (if i.val<2 then (if i.val<1 then 0 else 0) else (if i.val<3 then 3 else 9)))
def blind : Finset Kernel := Finset.univ.filter (fun x => ∀ i : Fin 4, split (wrong i) x=false)
theorem wrong_product : product wrong=1 := by decide +kernel
theorem wrong_blind_count : blind.card=54 := by decide +kernel
theorem wrong_blind_stable : ∀ i x, x ∈ blind → kernelRotation (wrong i) x ∈ blind := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
