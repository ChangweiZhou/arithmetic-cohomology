import RequestProject.Parshin.SwitchLineThickness.OrbitData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem partition_12 : ∀ i x, labels 12 (kernelRotation (representatives 12 i) x)=labels 12 x := by decide +kernel
theorem paths_12 : ∀ x, run (representatives 12) (paths 12 x) (roots 12 (labels 12 x))=x := by decide +kernel
theorem counts_12 : ∀ r, (cell 12 r).card=counts 12 r := by decide +kernel
theorem split_counts_12 : ∀ r i, ((cell 12 r).filter (fun x => split (representatives 12 i) x)).card=splitCounts 12 r i := by decide +kernel
theorem quarter_12 : ∀ r i, counts 12 r ≤ 4*splitCounts 12 r i := by decide +kernel
theorem partition_13 : ∀ i x, labels 13 (kernelRotation (representatives 13 i) x)=labels 13 x := by decide +kernel
theorem paths_13 : ∀ x, run (representatives 13) (paths 13 x) (roots 13 (labels 13 x))=x := by decide +kernel
theorem counts_13 : ∀ r, (cell 13 r).card=counts 13 r := by decide +kernel
theorem split_counts_13 : ∀ r i, ((cell 13 r).filter (fun x => split (representatives 13 i) x)).card=splitCounts 13 r i := by decide +kernel
theorem quarter_13 : ∀ r i, counts 13 r ≤ 4*splitCounts 13 r i := by decide +kernel
theorem partition_14 : ∀ i x, labels 14 (kernelRotation (representatives 14 i) x)=labels 14 x := by decide +kernel
theorem paths_14 : ∀ x, run (representatives 14) (paths 14 x) (roots 14 (labels 14 x))=x := by decide +kernel
theorem counts_14 : ∀ r, (cell 14 r).card=counts 14 r := by decide +kernel
theorem split_counts_14 : ∀ r i, ((cell 14 r).filter (fun x => split (representatives 14 i) x)).card=splitCounts 14 r i := by decide +kernel
theorem quarter_14 : ∀ r i, counts 14 r ≤ 4*splitCounts 14 r i := by decide +kernel
theorem partition_15 : ∀ i x, labels 15 (kernelRotation (representatives 15 i) x)=labels 15 x := by decide +kernel
theorem paths_15 : ∀ x, run (representatives 15) (paths 15 x) (roots 15 (labels 15 x))=x := by decide +kernel
theorem counts_15 : ∀ r, (cell 15 r).card=counts 15 r := by decide +kernel
theorem split_counts_15 : ∀ r i, ((cell 15 r).filter (fun x => split (representatives 15 i) x)).card=splitCounts 15 r i := by decide +kernel
theorem quarter_15 : ∀ r i, counts 15 r ≤ 4*splitCounts 15 r i := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
