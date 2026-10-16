import RequestProject.Parshin.SwitchLineThickness.OrbitData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem partition_8 : ∀ i x, labels 8 (kernelRotation (representatives 8 i) x)=labels 8 x := by decide +kernel
theorem paths_8 : ∀ x, run (representatives 8) (paths 8 x) (roots 8 (labels 8 x))=x := by decide +kernel
theorem counts_8 : ∀ r, (cell 8 r).card=counts 8 r := by decide +kernel
theorem split_counts_8 : ∀ r i, ((cell 8 r).filter (fun x => split (representatives 8 i) x)).card=splitCounts 8 r i := by decide +kernel
theorem quarter_8 : ∀ r i, counts 8 r ≤ 4*splitCounts 8 r i := by decide +kernel
theorem partition_9 : ∀ i x, labels 9 (kernelRotation (representatives 9 i) x)=labels 9 x := by decide +kernel
theorem paths_9 : ∀ x, run (representatives 9) (paths 9 x) (roots 9 (labels 9 x))=x := by decide +kernel
theorem counts_9 : ∀ r, (cell 9 r).card=counts 9 r := by decide +kernel
theorem split_counts_9 : ∀ r i, ((cell 9 r).filter (fun x => split (representatives 9 i) x)).card=splitCounts 9 r i := by decide +kernel
theorem quarter_9 : ∀ r i, counts 9 r ≤ 4*splitCounts 9 r i := by decide +kernel
theorem partition_10 : ∀ i x, labels 10 (kernelRotation (representatives 10 i) x)=labels 10 x := by decide +kernel
theorem paths_10 : ∀ x, run (representatives 10) (paths 10 x) (roots 10 (labels 10 x))=x := by decide +kernel
theorem counts_10 : ∀ r, (cell 10 r).card=counts 10 r := by decide +kernel
theorem split_counts_10 : ∀ r i, ((cell 10 r).filter (fun x => split (representatives 10 i) x)).card=splitCounts 10 r i := by decide +kernel
theorem quarter_10 : ∀ r i, counts 10 r ≤ 4*splitCounts 10 r i := by decide +kernel
theorem partition_11 : ∀ i x, labels 11 (kernelRotation (representatives 11 i) x)=labels 11 x := by decide +kernel
theorem paths_11 : ∀ x, run (representatives 11) (paths 11 x) (roots 11 (labels 11 x))=x := by decide +kernel
theorem counts_11 : ∀ r, (cell 11 r).card=counts 11 r := by decide +kernel
theorem split_counts_11 : ∀ r i, ((cell 11 r).filter (fun x => split (representatives 11 i) x)).card=splitCounts 11 r i := by decide +kernel
theorem quarter_11 : ∀ r i, counts 11 r ≤ 4*splitCounts 11 r i := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
