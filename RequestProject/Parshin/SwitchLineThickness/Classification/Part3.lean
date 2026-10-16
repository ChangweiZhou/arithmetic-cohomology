import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem select_12 : ∀ b c : Rotation, basisRelation ![0,12,b,c] →
    ∀ i : Fin 4, representatives (selector 12 b).1 i=
      conjugate (selector 12 b).2 ((![0,12,b,c]:Config) i) := by decide +kernel
theorem select_13 : ∀ b c : Rotation, basisRelation ![0,13,b,c] →
    ∀ i : Fin 4, representatives (selector 13 b).1 i=
      conjugate (selector 13 b).2 ((![0,13,b,c]:Config) i) := by decide +kernel
theorem select_14 : ∀ b c : Rotation, basisRelation ![0,14,b,c] →
    ∀ i : Fin 4, representatives (selector 14 b).1 i=
      conjugate (selector 14 b).2 ((![0,14,b,c]:Config) i) := by decide +kernel
theorem select_15 : ∀ b c : Rotation, basisRelation ![0,15,b,c] →
    ∀ i : Fin 4, representatives (selector 15 b).1 i=
      conjugate (selector 15 b).2 ((![0,15,b,c]:Config) i) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
