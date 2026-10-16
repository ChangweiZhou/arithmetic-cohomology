import RequestProject.Parshin.SwitchLineThickness.OrbitData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem partition_20 : ∀ i x, labels 20 (kernelRotation (representatives 20 i) x)=labels 20 x := by decide +kernel
theorem paths_20 : ∀ x, run (representatives 20) (paths 20 x) (roots 20 (labels 20 x))=x := by decide +kernel
theorem counts_20 : ∀ r, (cell 20 r).card=counts 20 r := by decide +kernel
theorem split_counts_20 : ∀ r i, ((cell 20 r).filter (fun x => split (representatives 20 i) x)).card=splitCounts 20 r i := by decide +kernel
theorem quarter_20 : ∀ r i, counts 20 r ≤ 4*splitCounts 20 r i := by decide +kernel
theorem partition_21 : ∀ i x, labels 21 (kernelRotation (representatives 21 i) x)=labels 21 x := by decide +kernel
theorem paths_21 : ∀ x, run (representatives 21) (paths 21 x) (roots 21 (labels 21 x))=x := by decide +kernel
theorem counts_21 : ∀ r, (cell 21 r).card=counts 21 r := by decide +kernel
theorem split_counts_21 : ∀ r i, ((cell 21 r).filter (fun x => split (representatives 21 i) x)).card=splitCounts 21 r i := by decide +kernel
theorem quarter_21 : ∀ r i, counts 21 r ≤ 4*splitCounts 21 r i := by decide +kernel
theorem partition_22 : ∀ i x, labels 22 (kernelRotation (representatives 22 i) x)=labels 22 x := by decide +kernel
theorem paths_22 : ∀ x, run (representatives 22) (paths 22 x) (roots 22 (labels 22 x))=x := by decide +kernel
theorem counts_22 : ∀ r, (cell 22 r).card=counts 22 r := by decide +kernel
theorem split_counts_22 : ∀ r i, ((cell 22 r).filter (fun x => split (representatives 22 i) x)).card=splitCounts 22 r i := by decide +kernel
theorem quarter_22 : ∀ r i, counts 22 r ≤ 4*splitCounts 22 r i := by decide +kernel
theorem partition_23 : ∀ i x, labels 23 (kernelRotation (representatives 23 i) x)=labels 23 x := by decide +kernel
theorem paths_23 : ∀ x, run (representatives 23) (paths 23 x) (roots 23 (labels 23 x))=x := by decide +kernel
theorem counts_23 : ∀ r, (cell 23 r).card=counts 23 r := by decide +kernel
theorem split_counts_23 : ∀ r i, ((cell 23 r).filter (fun x => split (representatives 23 i) x)).card=splitCounts 23 r i := by decide +kernel
theorem quarter_23 : ∀ r i, counts 23 r ≤ 4*splitCounts 23 r i := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
