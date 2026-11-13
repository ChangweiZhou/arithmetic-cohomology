module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentLineFrameEquation

/-!
# Original vertical component prime is nonzero on EVERY incident affine open

This is the missing nonzerodivisor input for the same-inclusion vertical
Cartier construction. The actual component immersion kernel on an affine
neighborhood of any component point equals the ORIGINAL prime of its
height-one generic point (already proved). That prime has height one
in the coordinate ring, so it is not the zero ideal.

The proof does not assume that the component is an effective Cartier
divisor or that its equation is nonzero. Integrality is an explicit
original regular-surface condition and gives the domain structure.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- At any original component point and any affine surface
neighborhood containing it, the SAME native immersion ideal is not
the zero ideal. This follows from the original height-one prime and
its already established affine-ideal identification. -/
theorem originalVerticalComponent_idealOn_ne_bot_atComponent
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (z : originalVerticalComponentScheme C x v hx)
    (U : C.X.Opens) (hU : IsAffineOpen U)
    (hz : originalVerticalComponentImmersion C x v hx z ∈ U) :
    (originalVerticalComponentImmersion C x v hx).ker.ideal ⟨U,hU⟩ ≠ ⊥ := by
  let i := originalVerticalComponentImmersion C x v hx
  have hxy : x.1 ⤳ i z := by
    apply specializes_iff_mem_closure.mpr
    rw [← originalVerticalComponentImmersion_range C x v hx]
    exact ⟨z,rfl⟩
  have hxU : x.1 ∈ U := hxy.mem_open U.2 hz
  letI : Nonempty U := ⟨⟨i z,hz⟩⟩
  letI : IsDomain Γ(C.X,U) := inferInstance
  rw [originalVerticalComponentImmersion_kernel_idealOn C x v hx U hU hxU]
  intro hbot
  have hheight := originalHeightOne_affinePrime_height C x U hU hxU
  rw [hbot, Ideal.height_bot] at hheight
  norm_num at hheight

end ArithCoh.Faltings.Calculus
