import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem select_20 : ∀ b c : Rotation, basisRelation ![0,20,b,c] →
    ∀ i : Fin 4, representatives (selector 20 b).1 i=
      conjugate (selector 20 b).2 ((![0,20,b,c]:Config) i) := by decide +kernel
theorem select_21 : ∀ b c : Rotation, basisRelation ![0,21,b,c] →
    ∀ i : Fin 4, representatives (selector 21 b).1 i=
      conjugate (selector 21 b).2 ((![0,21,b,c]:Config) i) := by decide +kernel
theorem select_22 : ∀ b c : Rotation, basisRelation ![0,22,b,c] →
    ∀ i : Fin 4, representatives (selector 22 b).1 i=
      conjugate (selector 22 b).2 ((![0,22,b,c]:Config) i) := by decide +kernel
theorem select_23 : ∀ b c : Rotation, basisRelation ![0,23,b,c] →
    ∀ i : Fin 4, representatives (selector 23 b).1 i=
      conjugate (selector 23 b).2 ((![0,23,b,c]:Config) i) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
