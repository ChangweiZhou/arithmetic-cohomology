import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem select_24 : ∀ b c : Rotation, basisRelation ![0,24,b,c] →
    ∀ i : Fin 4, representatives (selector 24 b).1 i=
      conjugate (selector 24 b).2 ((![0,24,b,c]:Config) i) := by decide +kernel
theorem select_25 : ∀ b c : Rotation, basisRelation ![0,25,b,c] →
    ∀ i : Fin 4, representatives (selector 25 b).1 i=
      conjugate (selector 25 b).2 ((![0,25,b,c]:Config) i) := by decide +kernel
theorem select_26 : ∀ b c : Rotation, basisRelation ![0,26,b,c] →
    ∀ i : Fin 4, representatives (selector 26 b).1 i=
      conjugate (selector 26 b).2 ((![0,26,b,c]:Config) i) := by decide +kernel
theorem select_27 : ∀ b c : Rotation, basisRelation ![0,27,b,c] →
    ∀ i : Fin 4, representatives (selector 27 b).1 i=
      conjugate (selector 27 b).2 ((![0,27,b,c]:Config) i) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
