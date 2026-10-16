import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem select_8 : ∀ b c : Rotation, basisRelation ![0,8,b,c] →
    ∀ i : Fin 4, representatives (selector 8 b).1 i=
      conjugate (selector 8 b).2 ((![0,8,b,c]:Config) i) := by decide +kernel
theorem select_9 : ∀ b c : Rotation, basisRelation ![0,9,b,c] →
    ∀ i : Fin 4, representatives (selector 9 b).1 i=
      conjugate (selector 9 b).2 ((![0,9,b,c]:Config) i) := by decide +kernel
theorem select_10 : ∀ b c : Rotation, basisRelation ![0,10,b,c] →
    ∀ i : Fin 4, representatives (selector 10 b).1 i=
      conjugate (selector 10 b).2 ((![0,10,b,c]:Config) i) := by decide +kernel
theorem select_11 : ∀ b c : Rotation, basisRelation ![0,11,b,c] →
    ∀ i : Fin 4, representatives (selector 11 b).1 i=
      conjugate (selector 11 b).2 ((![0,11,b,c]:Config) i) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
