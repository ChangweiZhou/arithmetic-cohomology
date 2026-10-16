import RequestProject.Parshin.SwitchLineThickness.OrbitData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem partition_0 : ∀ i x, labels 0 (kernelRotation (representatives 0 i) x)=labels 0 x := by decide +kernel
theorem paths_0 : ∀ x, run (representatives 0) (paths 0 x) (roots 0 (labels 0 x))=x := by decide +kernel
theorem counts_0 : ∀ r, (cell 0 r).card=counts 0 r := by decide +kernel
theorem split_counts_0 : ∀ r i, ((cell 0 r).filter (fun x => split (representatives 0 i) x)).card=splitCounts 0 r i := by decide +kernel
theorem quarter_0 : ∀ r i, counts 0 r ≤ 4*splitCounts 0 r i := by decide +kernel
theorem partition_1 : ∀ i x, labels 1 (kernelRotation (representatives 1 i) x)=labels 1 x := by decide +kernel
theorem paths_1 : ∀ x, run (representatives 1) (paths 1 x) (roots 1 (labels 1 x))=x := by decide +kernel
theorem counts_1 : ∀ r, (cell 1 r).card=counts 1 r := by decide +kernel
theorem split_counts_1 : ∀ r i, ((cell 1 r).filter (fun x => split (representatives 1 i) x)).card=splitCounts 1 r i := by decide +kernel
theorem quarter_1 : ∀ r i, counts 1 r ≤ 4*splitCounts 1 r i := by decide +kernel
theorem partition_2 : ∀ i x, labels 2 (kernelRotation (representatives 2 i) x)=labels 2 x := by decide +kernel
theorem paths_2 : ∀ x, run (representatives 2) (paths 2 x) (roots 2 (labels 2 x))=x := by decide +kernel
theorem counts_2 : ∀ r, (cell 2 r).card=counts 2 r := by decide +kernel
theorem split_counts_2 : ∀ r i, ((cell 2 r).filter (fun x => split (representatives 2 i) x)).card=splitCounts 2 r i := by decide +kernel
theorem quarter_2 : ∀ r i, counts 2 r ≤ 4*splitCounts 2 r i := by decide +kernel
theorem partition_3 : ∀ i x, labels 3 (kernelRotation (representatives 3 i) x)=labels 3 x := by decide +kernel
theorem paths_3 : ∀ x, run (representatives 3) (paths 3 x) (roots 3 (labels 3 x))=x := by decide +kernel
theorem counts_3 : ∀ r, (cell 3 r).card=counts 3 r := by decide +kernel
theorem split_counts_3 : ∀ r i, ((cell 3 r).filter (fun x => split (representatives 3 i) x)).card=splitCounts 3 r i := by decide +kernel
theorem quarter_3 : ∀ r i, counts 3 r ≤ 4*splitCounts 3 r i := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
