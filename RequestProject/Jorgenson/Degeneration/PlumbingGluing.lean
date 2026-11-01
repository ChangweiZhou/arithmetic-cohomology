module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Tactic

/-!
# Gluing two spaces along an open partial homeomorphism

A concrete quotient, with an explicit equivalence relation. Each piece embeds
openly and injectively, and the two embeddings cover the quotient. This is
the topological gluing used for the base complement and the plumbing neck.
No separation, compactness, or manifold conclusion is built into the data.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.OpenGluing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Same-piece points remain distinct; cross-piece points are identified
precisely on the specified overlap. -/
def Rel (e : OpenPartialHomeomorph X Y) : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl x' => x = x'
  | .inl x, .inr y => x ∈ e.source ∧ e x = y
  | .inr y, .inl x => x ∈ e.source ∧ e x = y
  | .inr y, .inr y' => y = y'

theorem rel_equivalence (e : OpenPartialHomeomorph X Y) : Equivalence (Rel e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    cases p <;> rfl
  · intro p q h
    cases p <;> cases q <;> simp only [Rel] at *
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  · intro p q r hpq hqr
    cases p with
    | inl x =>
      cases q with
      | inl x' =>
        simp only [Rel] at hpq
        subst x'
        exact hqr
      | inr y =>
        cases r with
        | inl x' =>
          exact e.injOn hpq.1 hqr.1 (hpq.2.trans hqr.2.symm)
        | inr y' =>
          exact ⟨hpq.1, hpq.2.trans hqr⟩
    | inr y =>
      cases q with
      | inl x =>
        cases r with
        | inl x' =>
          simp only [Rel] at hqr
          subst x'
          exact hpq
        | inr y' => exact hpq.2.symm.trans hqr.2
      | inr y' =>
        simp only [Rel] at hpq
        subst y'
        exact hqr

/-- The concrete gluing equivalence relation. -/
def setoid (e : OpenPartialHomeomorph X Y) : Setoid (X ⊕ Y) :=
  ⟨Rel e, rel_equivalence e⟩

/-- The glued space carries the quotient topology, not an assumed topology. -/
def Space (e : OpenPartialHomeomorph X Y) := Quotient (setoid e)

instance spaceTopology (e : OpenPartialHomeomorph X Y) : TopologicalSpace (Space e) :=
  inferInstanceAs (TopologicalSpace (Quotient (setoid e)))

def left (e : OpenPartialHomeomorph X Y) (x : X) : Space e := Quotient.mk _ (.inl x)
def right (e : OpenPartialHomeomorph X Y) (y : Y) : Space e := Quotient.mk _ (.inr y)

theorem left_injective (e : OpenPartialHomeomorph X Y) : Function.Injective (left e) := by
  intro x x' h
  exact Quotient.exact h

theorem right_injective (e : OpenPartialHomeomorph X Y) : Function.Injective (right e) := by
  intro y y' h
  exact Quotient.exact h

theorem left_eq_right (e : OpenPartialHomeomorph X Y) (x : X) (y : Y) :
    left e x = right e y ↔ x ∈ e.source ∧ e x = y :=
  ⟨Quotient.exact, fun h => Quotient.sound
    (show (setoid e).r (Sum.inl x) (Sum.inr y) from h)⟩

theorem cover (e : OpenPartialHomeomorph X Y) (p : Space e) :
    (∃ x, left e x = p) ∨ ∃ y, right e y = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    cases p with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩

theorem left_continuous (e : OpenPartialHomeomorph X Y) : Continuous (left e) :=
  continuous_quotient_mk'.comp continuous_inl

theorem right_continuous (e : OpenPartialHomeomorph X Y) : Continuous (right e) :=
  continuous_quotient_mk'.comp continuous_inr

theorem left_open (e : OpenPartialHomeomorph X Y) : IsOpenMap (left e) := by
  intro U hU
  change IsOpen ((Quotient.mk (setoid e)) ⁻¹' (left e '' U))
  apply isOpen_sum_iff.mpr
  constructor
  · have h : Sum.inl ⁻¹' ((Quotient.mk (setoid e)) ⁻¹' (left e '' U)) = U := by
      ext x
      exact ⟨fun ⟨x', hx', heq⟩ => (left_injective e heq) ▸ hx',
        fun hx => ⟨x, hx, rfl⟩⟩
    rw [h]
    exact hU
  · have h : Sum.inr ⁻¹' ((Quotient.mk (setoid e)) ⁻¹' (left e '' U)) =
        e '' (e.source ∩ U) := by
      ext y
      constructor
      · rintro ⟨x, hx, heq⟩
        exact ⟨x, ⟨((left_eq_right e x y).mp heq).1, hx⟩,
          ((left_eq_right e x y).mp heq).2⟩
      · rintro ⟨x, ⟨hs, hx⟩, rfl⟩
        exact ⟨x, hx, (left_eq_right e x (e x)).mpr ⟨hs, rfl⟩⟩
    rw [h]
    exact e.isOpen_image_source_inter hU

theorem right_open (e : OpenPartialHomeomorph X Y) : IsOpenMap (right e) := by
  intro U hU
  change IsOpen ((Quotient.mk (setoid e)) ⁻¹' (right e '' U))
  apply isOpen_sum_iff.mpr
  constructor
  · have h : Sum.inl ⁻¹' ((Quotient.mk (setoid e)) ⁻¹' (right e '' U)) =
        e.source ∩ e ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, heq⟩
        have hx := (left_eq_right e x y).mp heq.symm
        refine ⟨hx.1, ?_⟩
        change e x ∈ U
        rwa [hx.2]
      · rintro ⟨hs, hx⟩
        exact ⟨e x, hx, ((left_eq_right e x (e x)).mpr ⟨hs, rfl⟩).symm⟩
    rw [h]
    exact e.isOpen_inter_preimage hU
  · have h : Sum.inr ⁻¹' ((Quotient.mk (setoid e)) ⁻¹' (right e '' U)) = U := by
      ext y
      exact ⟨fun ⟨y', hy', heq⟩ => (right_injective e heq) ▸ hy',
        fun hy => ⟨y, hy, rfl⟩⟩
    rw [h]
    exact hU

theorem left_openEmbedding (e : OpenPartialHomeomorph X Y) : IsOpenEmbedding (left e) :=
  .of_continuous_injective_isOpenMap (left_continuous e) (left_injective e) (left_open e)

theorem right_openEmbedding (e : OpenPartialHomeomorph X Y) : IsOpenEmbedding (right e) :=
  .of_continuous_injective_isOpenMap (right_continuous e) (right_injective e) (right_open e)

/-- Two points in the same open piece can be separated in the glued space. -/
theorem separate_image {A Q : Type*} [TopologicalSpace A] [TopologicalSpace Q]
    [T2Space A] {f : A → Q} (hf : IsOpenEmbedding f) {a b : A} (hab : a ≠ b) :
    ∃ U V : Set Q, IsOpen U ∧ IsOpen V ∧ f a ∈ U ∧ f b ∈ V ∧ Disjoint U V := by
  obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation hab
  refine ⟨f '' U, f '' V, hf.isOpenMap _ hU, hf.isOpenMap _ hV,
    ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', heq⟩
  have h := hf.injective heq
  subst a'
  exact Set.disjoint_left.mp hd ha' hb'

/-- Closedness of the overlap graph separates points in different pieces. -/
theorem separate_cross (e : OpenPartialHomeomorph X Y)
    (hg : IsClosed {p : X × Y | p.1 ∈ e.source ∧ e p.1 = p.2})
    {x : X} {y : Y} (hne : left e x ≠ right e y) :
    ∃ U V : Set (Space e), IsOpen U ∧ IsOpen V ∧
      left e x ∈ U ∧ right e y ∈ V ∧ Disjoint U V := by
  have hxy : (x, y) ∈ {p : X × Y | p.1 ∈ e.source ∧ e p.1 = p.2}ᶜ :=
    fun h => hne ((left_eq_right e x y).mpr h)
  obtain ⟨U, V, hU, hV, hx, hy, hprod⟩ := isOpen_prod_iff.mp hg.isOpen_compl x y hxy
  refine ⟨left e '' U, right e '' V, left_open e _ hU, right_open e _ hV,
    ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
  exact (hprod (show (a, b) ∈ U ×ˢ V from ⟨ha, hb⟩))
    ((left_eq_right e a b).mp heq.symm)

/-- The Hausdorff conclusion is proved from a closed overlap graph, rather
than postulated for the quotient. -/
theorem hausdorff [T2Space X] [T2Space Y] (e : OpenPartialHomeomorph X Y)
    (hg : IsClosed {p : X × Y | p.1 ∈ e.source ∧ e p.1 = p.2}) : T2Space (Space e) := by
  constructor
  intro p q hpq
  rcases cover e p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rcases cover e q with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · exact separate_image (left_openEmbedding e) (fun h => hpq (congrArg (left e) h))
    · exact separate_cross e hg hpq
  · rcases cover e q with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := separate_cross e hg (Ne.symm hpq)
      exact ⟨V,U,hV,hU,hy,hx,hd.symm⟩
    · exact separate_image (right_openEmbedding e) (fun h => hpq (congrArg (right e) h))

end ArithCoh.Jorgenson.Degeneration.OpenGluing
