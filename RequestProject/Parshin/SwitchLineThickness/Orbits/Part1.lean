import RequestProject.Parshin.SwitchLineThickness.OrbitData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem partition_4 : ∀ i x, labels 4 (kernelRotation (representatives 4 i) x)=labels 4 x := by decide +kernel
theorem paths_4 : ∀ x, run (representatives 4) (paths 4 x) (roots 4 (labels 4 x))=x := by decide +kernel
theorem counts_4 : ∀ r, (cell 4 r).card=counts 4 r := by decide +kernel
theorem split_counts_4 : ∀ r i, ((cell 4 r).filter (fun x => split (representatives 4 i) x)).card=splitCounts 4 r i := by decide +kernel
theorem quarter_4 : ∀ r i, counts 4 r ≤ 4*splitCounts 4 r i := by decide +kernel
theorem partition_5 : ∀ i x, labels 5 (kernelRotation (representatives 5 i) x)=labels 5 x := by decide +kernel
theorem paths_5 : ∀ x, run (representatives 5) (paths 5 x) (roots 5 (labels 5 x))=x := by decide +kernel
theorem counts_5 : ∀ r, (cell 5 r).card=counts 5 r := by decide +kernel
theorem split_counts_5 : ∀ r i, ((cell 5 r).filter (fun x => split (representatives 5 i) x)).card=splitCounts 5 r i := by decide +kernel
theorem quarter_5 : ∀ r i, counts 5 r ≤ 4*splitCounts 5 r i := by decide +kernel
theorem partition_6 : ∀ i x, labels 6 (kernelRotation (representatives 6 i) x)=labels 6 x := by decide +kernel
theorem paths_6 : ∀ x, run (representatives 6) (paths 6 x) (roots 6 (labels 6 x))=x := by decide +kernel
theorem counts_6 : ∀ r, (cell 6 r).card=counts 6 r := by decide +kernel
theorem split_counts_6 : ∀ r i, ((cell 6 r).filter (fun x => split (representatives 6 i) x)).card=splitCounts 6 r i := by decide +kernel
theorem quarter_6 : ∀ r i, counts 6 r ≤ 4*splitCounts 6 r i := by decide +kernel
theorem partition_7 : ∀ i x, labels 7 (kernelRotation (representatives 7 i) x)=labels 7 x := by decide +kernel
theorem paths_7 : ∀ x, run (representatives 7) (paths 7 x) (roots 7 (labels 7 x))=x := by decide +kernel
theorem counts_7 : ∀ r, (cell 7 r).card=counts 7 r := by decide +kernel
theorem split_counts_7 : ∀ r i, ((cell 7 r).filter (fun x => split (representatives 7 i) x)).card=splitCounts 7 r i := by decide +kernel
theorem quarter_7 : ∀ r i, counts 7 r ≤ 4*splitCounts 7 r i := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
