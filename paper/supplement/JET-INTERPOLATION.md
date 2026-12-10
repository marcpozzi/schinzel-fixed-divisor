# Simultaneous jets and completion of all higher p-adic digits

Let N=p²+p+1, d=pN, K=(p+1)², and let Z be all N rational points of the projective plane over the field with p elements. A jet of length parameter m at a point means the full Taylor polynomial through degree m−1, taken in two affine coordinates centered there. A nonzero projective coordinate trivializes the space of homogeneous forms of degree d near each point. Different choices give equivalent jet maps.

## Interpolation at order p²

Every assignment of m=p²+1 jets at all points is attained by one homogeneous form of degree d. Here is an elementary proof by successive restriction to lines.

For a line L containing points with remaining multiplicities m_P≥1, the prescribed jets restrict to univariate jets of those orders on L. A homogeneous binary form of degree D on L attains all these restrictions whenever their total length is at most D+1. This follows from the usual univariate interpolation including infinity, or from the product of the corresponding linear factors with multiplicities on the projective line. Lift the resulting binary form to any ambient ternary form of degree D and subtract it from the prescribed jets, including at points off L. At a point on L the residual jet is divisible by a local equation of L, so division by L gives a jet of multiplicity m_P−1. Away from L one divides by a unit and keeps the multiplicity. A degree-(D−1) interpolant of these residual jets, multiplied by L and added back to the lift, solves the original interpolation problem. No field extension or division by the characteristic is involved.

Initially (p+1)m=d+1. Remove every residue line, in any order. If j lines have already been removed in a full round, the trace length on the next line is exactly (p+1)m−j, because each preceding line meets it in exactly one residue point. All points remain of positive multiplicity in every round used here. The remaining degree at that stage is D−j. After a full round the new uniform pair is (D−N,m−(p+1)); the slack D+1−(p+1)m grows by (p+1)²−N=p. After p−1 rounds the pair is (N,2). The last full round starts at multiplicity p+3, so decrementing once for each incident removed line never requires counting a negative multiplicity.

For the final pair, the product of all lines missing a given point P has degree p², is a unit at P and has order p at every other point. Multiply it by a linear form giving the desired first jet after division by this unit, and by a power of a chart coordinate nonzero at P to reach degree N (absorb the jet of this extra unit in the choice of the linear form). The jets at other points vanish. Sum over P. This finishes the full interpolation proof, including p=2.

## Newton coefficients and digit induction

At each projective residue point P choose an integer representative in its unit chart. For a homogeneous integral F, let aᵢⱼ be its ordinary integral Taylor coefficients in the two free chart coordinates centered at P. Thus F evaluated on that residue chart at P+p(Y,Z) is Σ aᵢⱼ p^(i+j) Y^i Z^j. For each pair (a,b), put

    C_ab = Σ_{i≥a,j≥b} aᵢⱼ p^(i+j−a−b) S(i,a) S(j,b),

where S denotes Stirling numbers of the second kind. This integer satisfies C_ab≡a_ab mod p. The coefficient of binom(Y,a)binom(Z,b) in F on this chart is p^(a+b) a! b! C_ab. Consequently p^K divides all chart values exactly when

    v_p(C_ab) ≥ max(0,K−w_ab),    w_ab=a+b+v_p(a!b!).

The binomial basis gives sufficiency. Integral forward differences of the values give necessity. Each C_ab is an integer-linear function of F, so a correction p^s G shifts C_ab by p^s C_ab(G).

Suppose a preliminary form satisfies these divisibilities up to coefficient digit s, namely p^min(s,max(0,K−w_ab)) divides every C_ab at every P. For any s≥p+1, the only coefficients needing their next digit fixed satisfy w_ab≤K−1−s≤p²+p−1. If a+b≥p²+1, then floor(a/p)+floor(b/p)≥floor((a+b)/p)−1≥p−1, and w_ab≥p²+p. Hence all required (a,b) have total order at most p². Assign the Taylor jet coefficients of G at P to −C_ab(F)/p^s mod p for just those pairs (zero is allowed in every unneeded position). The proved interpolation produces one degree-d correction over the residue field; lift its coefficients to integers. Because C_ab(G) equals its jet modulo p, F+p^s G satisfies the induction condition for s+1 everywhere. Repeat until s=K.

This completion requires the low-digit starting condition through s=p+1 for every chart; it makes no assumptions about how those initial digits are obtained. Preserving F mod p preserves p-primitivity. An input with a unit coordinate can be scaled into one tested chart modulo p^K by homogeneity. At an input whose entries are all divisible by p, the homogeneous degree d≥K already supplies the target power.
