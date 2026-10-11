# Parshin thickness demonstration — research deliverables

The main paper `PARSHIN_THICKNESS_FAMILY_THEOREM.md` / `.tex` / `.pdf` contains the geometric calculation `(lambda,delta0,delta1,H,kappa)=(3,26,0,1,10)` and its specialization to a family-level arithmetic thickness theorem with coefficient `5/13`, using published stable-moduli height and Noether inputs.

`verify_thickness_demo.py` checks exact symbolic identities, singular points, Hessians, node counts, and elementary prime arithmetic. `verification.json` records those checks. `NEXT_GATE.md` specifies the missing end-to-end Lean geometric producers.

Do not infer from the script that the arithmetic moduli/metric comparison has been formalized in Lean. Original Parshin's reduced/contracted-node conjecture remains open.
