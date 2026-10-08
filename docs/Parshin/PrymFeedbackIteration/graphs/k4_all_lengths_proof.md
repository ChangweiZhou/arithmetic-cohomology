# Negative common-cover graph defect for K4 with arbitrary positive edge lengths

Written proof, not Lean. The metric/Quillen identification is not part of this result.

Let Gamma be the rational tetrahedral stable genus-three graph, with positive edge lengths ell_e and total length L. Choose a spanning tree. The smoothing's mod-two homology decomposes G=A direct-sum B, dim A=dim B=3. The edge inertia a_e is its mod-two coedge; each vertex stabilizer is the two-dimensional span of the three incident coedges. Cover vertices are G/S_v, 16 over each base vertex; cover edges are G/<a_e>, 32 over each base edge, with length ell_e/2. Every cover vertex is rational, valence6, canonical weight4. Thus the cover has64vertices,192edges,b1=129,genus129, and delta_cover=16L. This is the explicit voltage/stabilizer model of the maximal mod-two admissible cover after slope-two base changes, not an arbitrary degree64 graph.

Finite character decomposition of its conductance Laplacian gives these nontrivial sectors:

* Seven characters with trivial A and nontrivial B: all four base vertices occur, and the conductance block is the signed K4 Laplacian M_chi. Its quadratic form is sum_e (u_v - sign_chi(e)u_w)^2/ell_e.
* Four nonzero A-characters annihilate one vertex stabilizer, each with eight choices of B. Their block is one-dimensional, diagonal sum_{e incident v}1/ell_e.
* The remaining twenty-four characters occur at no vertex and contribute no vertex Green term.

Write F_v for the sum over nontrivial sectors containing v of (M_chi inverse)_{vv}. (The complete graph Green witness is obtained by finite Walsh orthogonality as in the tripod note.) If K_base(v)=1, summation over fibers annihilates nontrivial cross-character terms and gives

theta_cover =64 theta_base +512 sum_v F_v.

This is a network identity. It is not a statement about an analytic anomaly.

## Bounding each signed-cycle sector

For a real signed cycle with negative total holonomy and total edge length t, fixing the value u_v=1 at a cycle vertex forces a total variation2 around the unfolded antiperiodic cycle. Weighted Cauchy gives energy >=4/t, with equality for the linear resistance-coordinate interpolation. Thus its inverse diagonal is t/4. Adding the remaining K4 edge energies cannot reduce this constrained minimum; consequently (M_chi inverse)_{vv} <=t/4 for any negative triangle containing v. This is a finite quadratic-form/Rayleigh proof; it can alternatively be checked from a three-vertex signed-cycle inverse.

The four triangle holonomies have product+1. Their classes span H1(K4,F2), so a nontrivial B-character has either two or four negative triangles. Six characters have two negative triangles, giving each of the six pairs once. One character has all four negative triangles. Every vertex belongs to at least one negative triangle.

If a character has negative triangles T1,T2 with lengths t1,t2, their two shared vertices each have inverse diagonal <=min(t1,t2)/4; the remaining two each have diagonal <=t1/4 or t2/4. Therefore sum_v inverse_diag <=(t1+t2+2min(t1,t2))/4 <=(t1+t2)/2. Across the six pairs, each triangle appears three times. The sum of all four triangle lengths is2L. The resulting sum of these six sectors' diagonals is <=3L.

For the all-negative-triangle character, average the three bounds through each vertex. Each triangle is counted at three vertices, giving sum_v inverse_diag <=(1/4)sum_T length(T)=L/2.

Hence all seven B-sectors contribute at most7L/2.

For each one-dimensional A-sector, reciprocal-conductance Cauchy gives

(sum_{incident e}1/ell_e)^(-1) <= (sum_{incident e}ell_e)/9.

There are eight repetitions at each vertex, and each edge is counted twice. Thus these sectors contribute at most16L/9. Consequently

sum_v F_v <= (95/18)L.

## Tau bound and strict defect sign

For an actual finite connected resistance network, the resistance triangle inequality gives |r(v,y)-r(w,y)|<=r(v,w)<=ell_e. On an edge, the resistance interpolation formula gives derivative

[r(w,y)-r(v,y)]/ell_e +(1-2x/ell_e)(1-r(v,w)/ell_e),

whose absolute value is <=1. The standard derivative-square formula for tau therefore gives tau<=totalLength/4. For this cover, tau_cover<=4L. The triangle inequality follows from nonnegativity of the voltage j_y(v,w), using the finite conductance maximum principle; no genus-specific epsilon estimate is needed.

Since epsilon_cover=(512/129)tau_cover+theta_cover/258 and epsilon_base=(8/3)tau_base+theta_base/6, the preceding exact identities and bounds give

T=(delta+epsilon)_cover -64(delta+epsilon)_base
 <= -(25136/1161)L -(512/3)tau_base -(448/43)theta_base
 <0.

All denominators are positive and tau_base,theta_base are nonnegative. This establishes the sign for every positive six-edge-length vector on the K4 cone. It does not establish the conjectural stronger global coefficient -1244/43, or cover any other cycle stratum automatically.

## Numerical cross-check

At all six base lengths1, exact Fourier and independent64vertex grounded-Laplacian inversions give tau_cover=11413/3072,theta_cover=40832/3,epsilon_cover=135/2,T=-2027/6. The independent inversions also agree at base lengths1,2,3,5,7,11. These are reproducibility checks, not the proof of all-length negativity.
