# A uniform negative common-cover defect on the three-elliptic-tail cone

This is a written mathematical proof, accompanied by exact Python/SymPy checks. It is not a Lean formalization, and it does not identify graph energy with an analytic anomaly.

Update, 2026-10-08: the tripod finite Poisson/Green, resistance, theta and
edge-integral calculations described below are now proved in
`RequestProject.Parshin.PrymTripodGreen`. See the
[formalization receipt](../../PrymTripodGreen/FORMALIZATION.md). That package
certifies all positive tripod lengths, with a conditional analytic consumer;
the continuous admissible and geometric metric realizations remain separate.
The later path and all-compact-type discussion below remains research source
material outside that new package.

## Graph and actual covering construction

Let the genus-three base graph be a tripod: rational center o, three genus-one tails v_1,v_2,v_3, with positive edge lengths a,b,c. Let H_i=(F_2)^2, G=H_1 x H_2 x H_3. The common-cover graph has central vertices G and tail-i vertices G/H_i. For every g in G there is an edge of length ell_i joining central vertex g to tail-i vertex g+H_i. Give every central vertex genus zero and every tail vertex genus one.

This is an explicit connected graph, not merely prescribed numerical graph counts. A path changing only the i-th H_i coordinate runs through one tail-i vertex, so all 64 centers lie in one connected component. There are 64 centers, 48 tails, and 192 edges. Every center has valence 3; every tail has valence 4. Thus b_1=192-112+1=81 and weighted genus is 81+48=129. Local degrees are 1 at centers, 4 at tails, and 1 on edges; hence the graph map is harmonic of degree 64. K_center=1 and K_tail=4, exactly the pullback of K_base=1 at each of its four vertices.

For the degeneration of the genuine maximal mod-2 Abel-Jacobi cover, this graph comes from the actual component monodromy: compact type gives H_1(C,F_2)=H_1(C_1,F_2) direct-sum H_1(C_2,F_2) direct-sum H_1(C_3,F_2); the rational center has trivial image; each elliptic tail has image H_i of order four; the separating node inertia is trivial. Component cosets and node cosets are therefore exactly those above. This geometric identification is a written construction argument and still requires a formalized degeneration/cover producer in Lean. The graph theorem below can be proved directly for the explicit finite graph without assuming the final epsilon or T formula.

## Poisson/Green witness from finite characters

Characters chi=(chi_1,chi_2,chi_3) of G have values +/-1. Let S be the nonempty set of indices with chi_i nontrivial. There are 3^|S| characters of support S. A character occurs on all central vertices; it occurs on tail-i vertices precisely when i is not in S.

Put h_S=(sum_{i in S} 1/ell_i)^(-1). The nontrivial-character conductance block M_S has indices o and i not in S. Its center diagonal is sum_i 1/ell_i; tail-i diagonal is 1/ell_i; center-tail-i entries are -1/ell_i; all other off-diagonal entries vanish. (These are rational functions in the actual positive edge lengths.) Its inverse has entries

- (o,o): h_S;
- (o,i) and (i,o): h_S;
- distinct tail entries (i,j): h_S;
- tail diagonal (i,i): ell_i+h_S.

Matrix multiplication verifies M_S times this matrix equals identity, using h_S times sum_{i in S}1/ell_i=1. The largest block has size 3 by 3; the trivial block is the 4 by 4 base star Laplacian, grounded at o, with tail diagonal inverse diag(a,b,c). Orthogonality of the 64 Walsh characters verifies the assembled Green kernel solves the actual cover Laplacian for every total-mass-zero charge. No arbitrary positive-definite Gram matrix is used. The normalization factor in this Green kernel is 1/64.

Define the sums of nontrivial-character diagonal inverse entries:

F_0 = 3(a+b+c) + 9(ab/(a+b)+ac/(a+c)+bc/(b+c)) + 27abc/(ab+ac+bc),

F_a = 15a+3b+3c+9bc/(b+c), and cyclic formulas for F_b,F_c.

For a tail-i and center endpoint of any edge of length ell_i, the effective resistance is

R_i=(31 ell_i+F_0-F_i)/64.

Indeed, the base Green contribution is ell_i/64. The nontrivial characters give diagonal F_0+F_i and twice the cross-diagonal sum. The latter sum is F_i-15 ell_i because only characters with i not in S appear on both endpoints.

For a fixed central reference y, resistance differences between the two endpoints of the lifted i-th edge have constant Fourier coefficient D_i/64, D_i=ell_i+F_i-F_0, and nontrivial coefficient 2h_S/64 for each support S containing i. Walsh Parseval therefore gives the exact squared-gradient sum

sum_{g in G} (r(g,y)-r(g+H_i,y))^2/ell_i
  = [D_i^2+4 sum_{S containing i}3^|S|h_S^2]/(64 ell_i).

The identity sum_{i in S}h_S^2/ell_i=h_S yields the actual tau formula

tau_cover = (1/256) sum_i D_i^2/ell_i + F_0/64 + (16/3)sum_i(ell_i-R_i)^2/ell_i.

This is the usual edge integral of the square of the derivative of effective resistance, divided by four. The resistance along an edge is endpoint interpolation plus x(ell_i-x)(1-R_i/ell_i)/ell_i; its derivative-square integral has no mixed term. Thus the tau formula is derived from the actual network solution and elementary interval integration.

The theta sum over all ordered vertices is

theta_cover = 384(a+b+c)+512(F_0+F_a+F_b+F_c).

To verify it, use K_cover=p^*K_base. The trivial Fourier sector contributes 64 theta_base, where theta_base=6(a+b+c). Every nontrivial cross term sums to zero over a vertex fiber. Its two diagonal terms give 4d(g-1) sum_v K_base(v)F_v=512 sum_v F_v.

For the base, delta=a+b+c, tau=(a+b+c)/4, theta=6(a+b+c), epsilon=5(a+b+c)/3. For the cover, delta=64(a+b+c), genus129, and epsilon=(512/129)tau+theta/258. All these statements are calculations of the actual polarized finite network; the final arithmetic/Quillen transfer is separate.

## Exact defect and an elementary sharp sign certificate

Write T=(delta+epsilon)_cover -64(delta+epsilon)_base. The preceding identities give

T=[8 sum_i D_i^2/ell_i +896(F_a+F_b+F_c)+408 F_0-38528(a+b+c)]/387.

Define

m42 = a^4b^2+a^4c^2+b^4a^2+b^4c^2+c^4a^2+c^4b^2;
m411 = a^4bc+ab^4c+abc^4;
m33 = a^3b^3+a^3c^3+b^3c^3;
m321 = a^3b^2c+a^3bc^2+a^2b^3c+ab^3c^2+a^2bc^3+ab^2c^3;
m222 = a^2b^2c^2;
P =119m42+238m411+178m33+494m321+672m222;
D_0=(a+b)(a+c)(b+c)(ab+ac+bc).

Clearing the known positive denominators yields the ring identity T=-16P/(43D_0). In particular all coefficients of P are positive, so T<0 for every positive a,b,c. More sharply,

P-(311/4)(a+b+c)D_0=(3/4)Q,
Q=55m42+110m411+30m33-67m321-348m222.

Let

S1=a^4(b-c)^2+b^4(a-c)^2+c^4(a-b)^2;
S2=(a-b)^2(a+b)+(a-c)^2(a+c)+(b-c)^2(b+c);
S3=(ab-ac)^2(ab+ac)+(ab-bc)^2(ab+bc)+(ac-bc)^2(ac+bc);
S4=c(a-b)^2+b(a-c)^2+a(b-c)^2.

There is the exact sum-of-squares identity

Q=55S1+110abc S2+15S3+58abc S4.

All terms are nonnegative for a,b,c>0. Equality forces a=b=c, and that case has equality. Consequently

T <= -(1244/43)(a+b+c) < 0,
with equality in the first inequality exactly when a=b=c.

For equal lengths ell, tau_cover=465ell/128, theta_cover=56448ell, epsilon_cover=10028ell/43, T=-3732ell/43. These equal-length values follow both from the Fourier calculation and direct exact inversion of the 111 by 111 grounded cover Laplacian.

## Formalization opportunity and limits

A useful Lean proof should construct the finite graph (vertices G disjoint-union the three G/H_i, edges Fin3 x G), prove its Laplacian/character decomposition, verify the displayed inverse for each nonempty support, derive the resistance and tau/theta finite sums, and only then prove the ring and SOS inequalities. Existing Envelope.GraphEnergy supplies integration by parts, solved-Poisson resistance, and Thomson's minimum principle; PrymIndependent.ParallelEnergy supplies explicit positive reciprocal-conductance identities; PrymMultiNode.ExchangeLattice supplies small Walsh/Kronecker matrices; Atlas.Graphs supplies polynomial derivative/interval integration and genus-three epsilon algebra. None currently identifies this new cover graph or its 112-vertex Green kernel automatically.

The graph sign is a boundary coefficient, not a global Quillen metric inequality. It does not construct the intrinsic-cover anomaly isometry, control wild integral lattices at two, or bound the multiplication kernel. An abstract finite harmonic cover cannot substitute for the maximal mod-2 cover: even an actual slope-one double cover of the single-loop genus-three graph (two genus-two vertices joined by two edges of length ell) has positive defect 76ell/45. Thus a general harmonic-cover monotonicity claim would be false.

The separate all-strata diagnostic enumerates 41 non-smooth stable genus-three graph types and tests nine positive rational length vectors for each. All 369 tests are negative, but those samples do not prove the all-positive-length statement outside the tripod cone.

## Proper generalization: every compact-type genus-three stable graph

There are exactly three non-smooth compact-type stable weighted graphs of genus three. Indeed, compact type means the graph is a tree and sum q_v=3. Every leaf has genus at least one. A genus-zero internal vertex has valence at least three, and an internal vertex of valence two has genus at least one. These constraints give only:

1. One edge between genera 1 and 2.
2. A two-edge path with three genus-one vertices.
3. The rational-center tripod with three genus-one leaves.

For the path of elliptic vertices, lengths a,b, use G=H_A x H_M x H_B, all |H|=4. The cover vertices are the three coset spaces G/H_v (16 vertices each), all of genus one, and the lifted edges are 64 copies of each base edge. There are 48 vertices,128 edges,b1=81,weighted genus129. Characters supported on S occur exactly at the base vertices outside S. The nonzero-character blocks are the corresponding principal submatrices of the base three-vertex Laplacian. Their largest size is 2 by 2. For example, when only endpoint A is excluded, the block on M,B is

[[1/a+1/b,-1/b],[-1/b,1/b]],
with inverse [[a,a],[a,a+b]]. If only M is excluded, the A and B blocks are separate, with inverses a and b. If both ends are excluded, the middle one-dimensional inverse is ab/(a+b). All remaining supports are immediate cyclic variants or empty.

The diagonal character sums are F_A=15a+3b, F_B=3a+15b, and F_M=3a+3b+9ab/(a+b). The same Laplacian/Parseval proof gives

tau_cover=(107a^2+106ab+107b^2)/(32(a+b)),
theta_cover=1152(11a^2+30ab+11b^2)/(a+b),
epsilon_cover=16(503a^2+1186ab+503b^2)/(129(a+b)),
T_path=-16(119a^2+178ab+119b^2)/(43(a+b)).

Equivalently T_path=-(1904/43)(a+b)+(960/43)ab/(a+b). The elementary square inequality (a-b)^2>=0 gives ab/(a+b)<=(a+b)/4, so

T_path<=-(1664/43)(a+b), with equality precisely a=b.

The previously checked one-edge graph has T_edge=-1904ell/43. Combined with the sharp tripod bound, this proves the uniform graph theorem

T_G <= -(1244/43) totalLength(Γ)

for every non-smooth compact-type genus-three stable graph and its actual maximal mod-2 cover graph. The coefficient is sharp, attained at the equilateral tripod. The smooth graph has both graph invariants zero, so the same inequality holds there with equality 0. No claim is made for graph-cycle strata, arbitrary analytic metrics, or arithmetic heights.

An independent finite-graph count provides a useful reproducibility check: our exhaustive stable-graph enumeration has edge-count distribution 1 smooth, then [2,5,9,12,8,5] types with 1 through 6 edges, agreeing with the published official admcycles stable_graphs(3,0) documentation. The compact-type distribution is [1,1,1,1]. Source: https://fchapoton2.gitlab.io/admcycles/decorated_graph.html. The base epsilon convention and base compact-type calculations also agree with Cinkir, Admissible Invariants of genus 3 Curves, Section3/Table1: https://arxiv.org/pdf/1405.7413. Neither agreement replaces a Lean proof of the new covering formulas.
