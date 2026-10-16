import RequestProject.Parshin.SwitchLineThickness.CompletenessData
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SwitchLineThickness.Model

def binaryMask (xs : List Point) : ℕ := (xs.map (fun x => 2^x.val)).foldl Nat.lor 0

theorem mask_bits_acc (xs : List Point) (acc : ℕ) (x : Point) :
    (((xs.map (fun v => 2^v.val)).foldl Nat.lor acc).testBit x.val=true) ↔
      acc.testBit x.val=true ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.foldl_cons,ih,List.mem_cons]
    have ht : (acc.lor (2^y.val)).testBit x.val=(acc.testBit x.val || (2^y.val).testBit x.val) :=
      Nat.testBit_or acc (2^y.val) x.val
    have hxy : y.val=x.val ↔ x=y := by constructor; intro h; exact (Fin.ext h).symm; intro h; exact congrArg Fin.val h.symm
    rw [ht,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,hxy]
    tauto

theorem mask_bits (xs : List Point) (x : Point) :
    (binaryMask xs).testBit x.val=true ↔ x ∈ xs := by
  simpa [binaryMask] using mask_bits_acc xs 0 x

theorem mask_eq_sets (xs ys : List Point) (h : binaryMask xs=binaryMask ys) :
    xs.toFinset=ys.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  rw [← mask_bits xs x,← mask_bits ys x,h]

theorem actual_basis : ∀ j, (spanPoints (basis j 0) (basis j 1) (basis j 2)).toFinset=candidate j := by decide +kernel
theorem basis_valid : ∀ j, independent (basis j 0) (basis j 1) (basis j 2) ∧
    pair (basis j 0) (basis j 1)=0 ∧ pair (basis j 0) (basis j 2)=0 ∧ pair (basis j 1) (basis j 2)=0 := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
