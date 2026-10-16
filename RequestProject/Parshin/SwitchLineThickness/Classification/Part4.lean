import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem select_16 : ∀ b c : Rotation, basisRelation ![0,16,b,c] →
    ∀ i : Fin 4, representatives (selector 16 b).1 i=
      conjugate (selector 16 b).2 ((![0,16,b,c]:Config) i) := by decide +kernel
theorem select_17 : ∀ b c : Rotation, basisRelation ![0,17,b,c] →
    ∀ i : Fin 4, representatives (selector 17 b).1 i=
      conjugate (selector 17 b).2 ((![0,17,b,c]:Config) i) := by decide +kernel
theorem select_18 : ∀ b c : Rotation, basisRelation ![0,18,b,c] →
    ∀ i : Fin 4, representatives (selector 18 b).1 i=
      conjugate (selector 18 b).2 ((![0,18,b,c]:Config) i) := by decide +kernel
theorem select_19 : ∀ b c : Rotation, basisRelation ![0,19,b,c] →
    ∀ i : Fin 4, representatives (selector 19 b).1 i=
      conjugate (selector 19 b).2 ((![0,19,b,c]:Config) i) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
