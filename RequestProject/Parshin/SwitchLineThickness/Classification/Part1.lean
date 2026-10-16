import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem select_4 : ∀ b c : Rotation, basisRelation ![0,4,b,c] →
    ∀ i : Fin 4, representatives (selector 4 b).1 i=
      conjugate (selector 4 b).2 ((![0,4,b,c]:Config) i) := by decide +kernel
theorem select_5 : ∀ b c : Rotation, basisRelation ![0,5,b,c] →
    ∀ i : Fin 4, representatives (selector 5 b).1 i=
      conjugate (selector 5 b).2 ((![0,5,b,c]:Config) i) := by decide +kernel
theorem select_6 : ∀ b c : Rotation, basisRelation ![0,6,b,c] →
    ∀ i : Fin 4, representatives (selector 6 b).1 i=
      conjugate (selector 6 b).2 ((![0,6,b,c]:Config) i) := by decide +kernel
theorem select_7 : ∀ b c : Rotation, basisRelation ![0,7,b,c] →
    ∀ i : Fin 4, representatives (selector 7 b).1 i=
      conjugate (selector 7 b).2 ((![0,7,b,c]:Config) i) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
