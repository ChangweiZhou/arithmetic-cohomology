import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymSeparating

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def SplitRoot (a : A) (b : B) := {x : A × B // x ≠ (a,b)}
def RootStrata (a : A) (b : B) :=
  {x : A // x ≠ a} ⊕ ({y : B // y ≠ b} ⊕ ({x : A // x ≠ a} × {y : B // y ≠ b}))

def stratumRoot (a : A) (b : B) : RootStrata a b → SplitRoot a b
  | .inl x => ⟨(x.val,b),fun h => x.property (congrArg Prod.fst h)⟩
  | .inr (.inl y) => ⟨(a,y.val),fun h => y.property (congrArg Prod.snd h)⟩
  | .inr (.inr (x,y)) => ⟨(x.val,y.val),fun h => x.property (congrArg Prod.fst h)⟩

def rootStratum (a : A) (b : B) (x : SplitRoot a b) : RootStrata a b :=
  if ha : x.val.1=a then
    .inr (.inl ⟨x.val.2,fun hb => x.property (Prod.ext ha hb)⟩)
  else if hb : x.val.2=b then .inl ⟨x.val.1,ha⟩
  else .inr (.inr (⟨x.val.1,ha⟩,⟨x.val.2,hb⟩))

/-- Actual decomposition for arbitrary pointed finite sets; no root census
or curve cohomology theorem is assumed. -/
def rootStrataEquiv (a : A) (b : B) : RootStrata a b ≃ SplitRoot a b where
  toFun := stratumRoot a b
  invFun := rootStratum a b
  left_inv x := by
    rcases x with x | (y | ⟨x,y⟩)
    · simp [rootStratum,stratumRoot,x.property]
    · simp [rootStratum,stratumRoot,y.property]
    · simp [rootStratum,stratumRoot,x.property,y.property]
  right_inv x := by
    apply Subtype.ext
    by_cases ha : x.val.1=a
    · simp only [rootStratum,dif_pos ha,stratumRoot]
      exact Prod.ext ha.symm rfl
    · by_cases hb : x.val.2=b
      · simp only [rootStratum,dif_neg ha,dif_pos hb,stratumRoot]
        exact Prod.ext rfl hb.symm
      · simp only [rootStratum,dif_neg ha,dif_neg hb,stratumRoot]

instance (a : A) (b : B) [Fintype A] [Fintype B] : Fintype (SplitRoot a b) :=
  inferInstanceAs (Fintype {x : A × B // x ≠ (a,b)})
instance (a : A) (b : B) [Fintype A] [Fintype B] : Fintype (RootStrata a b) :=
  inferInstanceAs (Fintype (_ ⊕ (_ ⊕ (_ × _))))

theorem root_strata_card (a : A) (b : B) [Fintype A] [Fintype B] :
    Fintype.card (SplitRoot a b) =
      Fintype.card {x : A // x ≠ a}+Fintype.card {y : B // y ≠ b}+
        Fintype.card {x : A // x ≠ a}*Fintype.card {y : B // y ≠ b} := by
  rw [←Fintype.card_congr (rootStrataEquiv a b)]
  simp [RootStrata,Nat.add_assoc]

abbrev EllipticLabels := Fin 2 → ZMod 2
abbrev GenusTwoLabels := Fin 4 → ZMod 2
abbrev EllipticNonzero := {x : EllipticLabels // x ≠ 0}
abbrev GenusTwoNonzero := {x : GenusTwoLabels // x ≠ 0}

theorem elliptic_nonzero_count : Fintype.card EllipticNonzero=3 := by decide
theorem genus_two_nonzero_count : Fintype.card GenusTwoNonzero=15 := by decide
theorem both_nonzero_count : Fintype.card (EllipticNonzero × GenusTwoNonzero)=45 := by
  rw [Fintype.card_prod,elliptic_nonzero_count,genus_two_nonzero_count]
theorem separating_root_count : Fintype.card (SplitRoot (0:EllipticLabels) (0:GenusTwoLabels))=63 := by
  rw [root_strata_card]
  norm_num [elliptic_nonzero_count,genus_two_nonzero_count]

end ArithCoh.Parshin.PrymSeparating
