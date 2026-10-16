import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem select_0 : ∀ b c : Rotation, basisRelation ![0,0,b,c] →
    ∀ i : Fin 4, representatives (selector 0 b).1 i=
      conjugate (selector 0 b).2 ((![0,0,b,c]:Config) i) := by decide +kernel
theorem select_1 : ∀ b c : Rotation, basisRelation ![0,1,b,c] →
    ∀ i : Fin 4, representatives (selector 1 b).1 i=
      conjugate (selector 1 b).2 ((![0,1,b,c]:Config) i) := by decide +kernel
theorem select_2 : ∀ b c : Rotation, basisRelation ![0,2,b,c] →
    ∀ i : Fin 4, representatives (selector 2 b).1 i=
      conjugate (selector 2 b).2 ((![0,2,b,c]:Config) i) := by decide +kernel
theorem select_3 : ∀ b c : Rotation, basisRelation ![0,3,b,c] →
    ∀ i : Fin 4, representatives (selector 3 b).1 i=
      conjugate (selector 3 b).2 ((![0,3,b,c]:Config) i) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
