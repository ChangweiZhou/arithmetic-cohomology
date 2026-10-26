module

public import RequestProject.PNCohomology.CechSystem
public import RequestProject.SheafCohomology.Flasque
public import RequestProject.PNCohomology.FlasqueCechGluingCore
public import RequestProject.PNCohomology.FlasqueCechRelativeExactCore
public import RequestProject.PNCohomology.InjectiveCechExactCore
public import RequestProject.PNCohomology.SheafCechMapCore
public import RequestProject.PNCohomology.SheafOpenSystemCore
public import RequestProject.PNCohomology.SheafStandardSystemCore

/-!
# Iteration 3: Čech systems of abelian sheaves; flasque sheaves are Čech-acyclic in all degrees

* `OpenSys X ι`: a family of opens `O I` indexed by `I : Finset ι` with `O (I ∪ J) = O I ⊓ O J`
  (e.g. `O I = V ⊓ ⋂_{i ∈ I} Uᵢ`, or `O I = D₊(∏_{i∈I} Xᵢ)`).  `O ∅` is the covered open.
* `sys F O`: the Čech system `I ↦ F(O I)` of an abelian sheaf, with the actual restriction maps.
* `glue0`: degree-0 Čech cocycles of a flasque sheaf come from `F(O ∅)` (sheaf gluing on
  `⋃ O {i}`, then flasque extension).
* `flasque_exactAt`: **the Čech complex of a flasque sheaf is exact in every degree**, for every
  finite family of opens.  The proof is by induction on the index set, splitting off its largest
  element `a`: the part of a cocycle on the sets containing `a` is a cocycle of the shifted system
  `I ↦ F(O (I ∪ {a}))` (`OpenSys.shift`), to which the induction hypothesis applies again.

Since injective abelian sheaves are flasque (`injective_sres_surjective`, Round 3B), injective
sheaves are Čech-acyclic in all positive degrees (`injective_exactAt`).
-/

@[expose] public section

noncomputable section

universe u u'

namespace ArithCoh.SheafCech

open CategoryTheory Opposite TopologicalSpace Finset ArithCoh.SheafCoh ArithCoh.CechSys

variable {X : TopCat.{u}} {ι : Type u'} [LinearOrder ι]

namespace OpenSys

variable (O : OpenSys X ι)

end OpenSys

variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

@[simp] lemma sys_ρ (O : OpenSys X ι) {I J : Finset ι} (h : I ⊆ J)
    (x : F.val.obj (op (O.O I))) : (sys F O).ρ h x = sres F (O.anti h) x := rfl

/-! ### Standard open systems and cochain maps -/

variable {F} {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}

variable (F)

end ArithCoh.SheafCech
