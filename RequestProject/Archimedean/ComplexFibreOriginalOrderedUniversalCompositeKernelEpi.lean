import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceSheafMapCoordinates
import RequestProject.DRR.Divisor.ClosedUnitEpi
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# ORIGINAL universal double: epi of the ACTUAL composite-kernel arrow

The first missing global rank-two producer had been reduced to
the original incidence restriction
    I(s1) → i_*I(j1)
for true scheme morphisms j1:B→D, i:D→T and s1=j1≫i.

The kernel-cokernel exact sequence of a COMPOSITION already
exists in pinned Mathlib:
  0→ker f→ker(f≫g)→ker g→coker f→...

Use it with the genuinely surjective closed immersion structure
map f:O_T→i_*O_D and the actual sheaf map
g:i_*O_D→i_*j1_*O_B. Since f is EPI,
coker f=0, so the CANONICAL map of kernels
    ker(f≫g) → ker g
is EPI. No flatness, point separation or chosen frame is used.

We construct the generic categorical lemma directly from the
PINNED kernelCokernelCompSequence_exact; then specialize
to both true original ordered incidence sections.

The previous source constructs the ACTUAL sheaf comparison map
I(j≫i)→i_*I(j), and identifies its open-section formula.
It remains to prove its explicit conjugacy with the kernel.map
arrow via the two canonical kernel isomorphisms; only after
that comparison may we classify the ACTUAL sheaf map as epi.
Kernel equality with I1I2 and finite-flat rank two remain
separate, unproved goals. The current module never postulates
those conclusions as hypotheses.

Source only; no Lean/Lake/CI, existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- Standard exactness consequence of the genuine
kernel–cokernel sequence of a composite: if f is epi,
the canonical induced map ker(f≫g)→ker(g) is epi.
No use of free/projective module hypotheses. -/
theorem kernelMap_epi_of_first_epi
    {C : Type*} [Category C] [Abelian C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Epi f] :
    Epi (kernel.map (f ≫ g) g f (𝟙 _) (by simp)) := by
  let k := kernel.map (f ≫ g) g f (𝟙 _) (by simp)
  have hδ : kernelCokernelCompSequence.δ f g = 0 := by
    rw [kernelCokernelCompSequence.δ_fac,
      cokernel.π_of_epi, comp_zero, neg_zero]
  have hex :
      (ShortComplex.mk k (kernelCokernelCompSequence.δ f g)
        (by simp [kernelCokernelCompSequence.δ_fac])).Exact := by
    simpa only [kernelCokernelCompSequence, k] using
      (kernelCokernelCompSequence_exact f g).exact 1
  rw [hδ] at hex
  exact (ShortComplex.exact_iff_epi (S :=
    (ShortComplex.mk k (0 : kernel g ⟶ cokernel f) (by simp))) rfl).mp hex

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The TRUE original first incidence composite-kernel map,
with the ACTUAL original double closed immersion and actual
first section j1, is a categorical epimorphism of O_T sheaves.
The first arrow is genuinely epi because i is a closed immersion. -/
theorem complexFibreOriginalOrderedFirstComposite_kernelMap_epi :
    Epi (kernel.map
      (structureSheafMap (complexFibreOriginalOrderedDoubleImmersion C σ) ≫
        (Scheme.Modules.pushforward
          (complexFibreOriginalOrderedDoubleImmersion C σ)).map
          (structureSheafMap
            (complexFibreOriginalOrderedDoubleFirstSection C σ)))
      ((Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleImmersion C σ)).map
          (structureSheafMap
            (complexFibreOriginalOrderedDoubleFirstSection C σ)))
      (structureSheafMap
        (complexFibreOriginalOrderedDoubleImmersion C σ))
      (𝟙 _) (by simp)) := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  letI : Epi (structureSheafMap i) :=
    ArithCoh.DRR.Divisor.structureSheafMap_epi i
  exact kernelMap_epi_of_first_epi (structureSheafMap i)
    ((Scheme.Modules.pushforward i).map (structureSheafMap j))

/-- The second true universal incidence gives the other
canonical epi of ACTUAL composite sheaf kernels, with no
diagonal-point exception. -/
theorem complexFibreOriginalOrderedSecondComposite_kernelMap_epi :
    Epi (kernel.map
      (structureSheafMap (complexFibreOriginalOrderedDoubleImmersion C σ) ≫
        (Scheme.Modules.pushforward
          (complexFibreOriginalOrderedDoubleImmersion C σ)).map
          (structureSheafMap
            (complexFibreOriginalOrderedDoubleSecondSection C σ)))
      ((Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleImmersion C σ)).map
          (structureSheafMap
            (complexFibreOriginalOrderedDoubleSecondSection C σ)))
      (structureSheafMap
        (complexFibreOriginalOrderedDoubleImmersion C σ))
      (𝟙 _) (by simp)) := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  letI : Epi (structureSheafMap i) :=
    ArithCoh.DRR.Divisor.structureSheafMap_epi i
  exact kernelMap_epi_of_first_epi (structureSheafMap i)
    ((Scheme.Modules.pushforward i).map (structureSheafMap j))

end ArithCoh.Archimedean
