import RequestProject.Parshin.PrymKernelObstructions.Normalization

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymG3Iteration
open ArithCoh.Parshin.PrymKernelObstructions

section Classes
variable {A : Type*} [AddCommGroup A]

/-- Source and kernel corrections cancel in the actual comparison-line
class expression, once the specific extension identifications are supplied. -/
theorem source_kernel_correction_cancels (F Edesc Einv Kdesc Kinv D₀ : A)
    (hE : Edesc=Einv+(24:ℤ)•D₀) (hK : Kdesc=Kinv+(24:ℤ)•D₀) :
    fullComparisonClass Edesc F Kdesc=fullComparisonClass Einv F Kinv := by
  simp only [fullComparisonClass,hE,hK]
  abel

theorem normalized_extension_correction (F Edesc Einv D₀ : A)
    (hE : Edesc=Einv+(24:ℤ)•D₀) :
    normalizedPacketClass 63 Einv F=normalizedPacketClass 63 Edesc F+(48:ℤ)•D₀ := by
  simp only [normalizedPacketClass,hE,smul_add,smul_smul]
  norm_num
  abel

end Classes
end ArithCoh.Parshin.PrymG3Iteration
