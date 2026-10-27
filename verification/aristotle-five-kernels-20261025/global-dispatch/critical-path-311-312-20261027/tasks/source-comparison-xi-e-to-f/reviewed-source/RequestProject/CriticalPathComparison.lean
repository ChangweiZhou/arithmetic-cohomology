module

public import Mathlib

/-!
# Critical path IUT III, Thm 3.11 → Cor 3.12, Step (xi-e) → (xi-f): abstract kernel

This file is an *abstract conditional* kernel.  It does **not** formalize Inter-universal
Teichmüller theory, Theorem 3.11 or Corollary 3.12.  It isolates the order-theoretic shape of the
inference (xi-e) ⇒ (xi-f) as described in `CriticalPath311To312_Report.md` and proves:

* `XiPackage.counterexample` : the explicitly listed abstract package (output lower interval,
  prime-strip relation between every output possibility and the input q-pilot, volume
  invariance under Ind1/Ind2, upper inequality under Ind3) does **not** imply `a ≤ B`.
* `XiPackage.le_of_approx_witness` : an approximating family of output possibilities whose
  volumes come within every `ε > 0` of (or exceed) the input value `a` suffices for `a ≤ B`.
* `XiPackage.le_of_rel_vol_mono` : a prime-strip relation that does not increase volume in the
  direction input → output suffices.
* `XiPackage.le_iff_approx_witness` : the approximate-witness condition is also necessary,
  i.e. it is the weakest sufficient condition expressible in this package.

Source labels in the field docstrings refer to the user's paraphrase of the public source
(the PDF itself could not be accessed in this session; see the report).
-/

@[expose] public section

namespace CriticalPath311To312

/-- The explicit abstract package extracted from Steps (xi-c)–(xi-e).
`vol` is the (procession-normalized) log-volume; `a = vol qPilot` stands for `-|log(q)|`,
`B : EReal` stands for `-|log(Θ)|` (allowed to be `+∞`, but not `-∞`). -/
structure XiPackage where
  /-- Objects in the column-1 container (possible outputs and the input q-pilot). -/
  Obj : Type
  /-- Log-volume of an object (procession-normalized, (x) / Prop. 3.9(iv)). -/
  vol : Obj → ℝ
  /-- Output possibilities of the multiradial algorithm, after holomorphic hull ((xi-c)/(xi-d)). -/
  output : Set Obj
  /-- The input q-pilot object, computed in the column-1 holomorphic structure ((xi-a)/(xi-g)). -/
  qPilot : Obj
  /-- The bound `B = -|log(Θ)|`, possibly `+∞`. -/
  B : EReal
  B_ne_bot : B ≠ ⊥
  /-- "Related through prime-strip isomorphisms" ((xi-e)); IPL/SHE/APT, Remark 3.11.1. -/
  primeStripRel : Obj → Obj → Prop
  rel_equiv : Equivalence primeStripRel
  /-- Ind1/Ind2 indeterminacies: log-volume invariant ((x), Thm 3.11). -/
  ind12 : Obj → Obj → Prop
  ind12_vol : ∀ x y, ind12 x y → vol x = vol y
  /-- Ind3 indeterminacy: log-volume only satisfies an upper inequality ((x), Thm 3.11). -/
  ind3 : Obj → Obj → Prop
  ind3_vol : ∀ x y, ind3 x y → vol y ≤ vol x
  /-- (xi-d): every output possibility has log-volume `≤ B`. -/
  output_le : ∀ x ∈ output, (vol x : EReal) ≤ B
  /-- (xi-d): the output volumes fill the lower interval `{λ ∈ ℝ | λ ≤ B}`. -/
  output_fill : ∀ t : ℝ, (t : EReal) ≤ B → ∃ x ∈ output, vol x = t
  /-- Output possibilities are closed under the indeterminacies. -/
  output_ind_closed : ∀ x ∈ output, ∀ y, (ind12 x y ∨ ind3 x y) → y ∈ output
  /-- (xi-e): every output possibility is related by prime-strip isomorphisms to the q-pilot. -/
  output_related : ∀ x ∈ output, primeStripRel x qPilot

namespace XiPackage

variable (P : XiPackage)

/-- The output set is nonempty (uses `B ≠ -∞`). -/
theorem output_nonempty : ∃ x ∈ P.output, True := by
  by_cases hB : P.B = ⊤
  · obtain ⟨x, hx, -⟩ := P.output_fill 0 (by simp [hB])
    exact ⟨x, hx, trivial⟩
  · obtain ⟨x, hx, -⟩ := P.output_fill P.B.toReal (by
      rw [EReal.coe_toReal hB P.B_ne_bot])
    exact ⟨x, hx, trivial⟩

/-- **Sufficient (approximation) condition.** If for every `ε > 0` some output possibility has
volume at least `a - ε`, then `a ≤ B` (in `EReal`; trivially true when `B = +∞`). -/
theorem le_of_approx_witness
    (h : ∀ ε > (0 : ℝ), ∃ x ∈ P.output, P.vol P.qPilot ≤ P.vol x + ε) :
    (P.vol P.qPilot : EReal) ≤ P.B := by
  by_cases hB : P.B = ⊤
  · simp [hB]
  have hBr : (P.B.toReal : EReal) = P.B := EReal.coe_toReal hB P.B_ne_bot
  rw [← hBr, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, hx, hax⟩ := h ε hε
  have hxB := P.output_le x hx
  rw [← hBr, EReal.coe_le_coe_iff] at hxB
  linarith

/-- **Sufficient (value-preserving transport) condition.** If the prime-strip relation never
increases log-volume from the input to the output side, then `a ≤ B`. -/
theorem le_of_rel_vol_mono
    (hmono : ∀ x y, P.primeStripRel x y → P.vol y ≤ P.vol x) :
    (P.vol P.qPilot : EReal) ≤ P.B := by
  obtain ⟨x, hx, -⟩ := P.output_nonempty
  have h1 : P.vol P.qPilot ≤ P.vol x := hmono x P.qPilot (P.output_related x hx)
  exact le_trans (EReal.coe_le_coe_iff.mpr h1) (P.output_le x hx)

/-- The approximate-witness condition is also necessary: it is exactly the weakest
condition in this package yielding `a ≤ B`. -/
theorem le_iff_approx_witness :
    (P.vol P.qPilot : EReal) ≤ P.B ↔
      ∀ ε > (0 : ℝ), ∃ x ∈ P.output, P.vol P.qPilot ≤ P.vol x + ε := by
  refine ⟨fun h ε hε => ?_, P.le_of_approx_witness⟩
  obtain ⟨x, hx, hv⟩ := P.output_fill _ h
  exact ⟨x, hx, by rw [hv]; linarith⟩

end XiPackage

/-- The concrete counterexample package: objects are real numbers, volume is the identity,
outputs are `(-∞, 0]`, the q-pilot is `1`, `B = 0`, and *every* pair of objects is related by
"prime-strip isomorphisms" (the relation forgets volume). Ind1/Ind2 are equality,
Ind3 is "volume does not increase". -/
noncomputable def counterexamplePackage : XiPackage where
  Obj := ℝ
  vol := id
  output := {t | t ≤ 0}
  qPilot := 1
  B := 0
  B_ne_bot := by simp
  primeStripRel := fun _ _ => True
  rel_equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  ind12 := Eq
  ind12_vol := fun _ _ h => by simp [h]
  ind3 := fun x y => y ≤ x
  ind3_vol := fun _ _ h => h
  output_le := fun x hx => by
    simpa using (EReal.coe_le_coe_iff.mpr (show x ≤ 0 from hx))
  output_fill := fun t ht => ⟨t, by
    show t ≤ 0
    exact_mod_cast ht, rfl⟩
  output_ind_closed := fun x hx y h => by
    show y ≤ 0
    rcases h with h | h
    · subst h; exact hx
    · exact le_trans h hx
  output_related := fun _ _ => trivial

/-- **Counterexample to the explicit abstract package**: all listed fields hold, yet
`a ≤ B` fails (`a = 1`, `B = 0`). This is *not* a refutation of the published Corollary 3.12;
it shows that the listed package omits a volume-compatibility property of the relation. -/
theorem XiPackage.counterexample :
    ∃ P : XiPackage, ¬ ((P.vol P.qPilot : EReal) ≤ P.B) := by
  refine ⟨counterexamplePackage, ?_⟩
  show ¬ (((1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal))
  rw [EReal.coe_le_coe_iff]
  norm_num

end CriticalPath311To312

end
