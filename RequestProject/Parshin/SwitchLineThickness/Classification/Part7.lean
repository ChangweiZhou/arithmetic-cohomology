import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem select_28 : ∀ b c : Rotation, basisRelation ![0,28,b,c] →
    ∀ i : Fin 4, representatives (selector 28 b).1 i=
      conjugate (selector 28 b).2 ((![0,28,b,c]:Config) i) := by decide +kernel
theorem select_29 : ∀ b c : Rotation, basisRelation ![0,29,b,c] →
    ∀ i : Fin 4, representatives (selector 29 b).1 i=
      conjugate (selector 29 b).2 ((![0,29,b,c]:Config) i) := by decide +kernel
theorem select_30 : ∀ b c : Rotation, basisRelation ![0,30,b,c] →
    ∀ i : Fin 4, representatives (selector 30 b).1 i=
      conjugate (selector 30 b).2 ((![0,30,b,c]:Config) i) := by decide +kernel
theorem select_31 : ∀ b c : Rotation, basisRelation ![0,31,b,c] →
    ∀ i : Fin 4, representatives (selector 31 b).1 i=
      conjugate (selector 31 b).2 ((![0,31,b,c]:Config) i) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
