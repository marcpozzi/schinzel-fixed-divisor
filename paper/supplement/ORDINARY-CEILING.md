# The unrestricted ceiling in every Moore degree

Fix a prime p. Set N=p²+p+1, d=pN and K=(p+1)². For a ternary integral form F with a p-unit coefficient let e be the minimum of v_p(F(x)) over its integer arguments, with v_p(0)=∞. Then e≤K. Combined with the explicit split lower witness of exponent K−1, the unrestricted maximum has exactly two possibilities, K−1 and K. Thus the positive certificates at 5 and 7 give the exact unrestricted maxima independently of the negative alternating-matrix searches.

## Restriction inequality

Let L be any residue line. Apply an integral determinant-unit-at-p coordinate change taking it to the coordinate line X=0. Such a change can be taken unimodular, for example by normalizing a nonzero component to one in F_p and using an integral shear and a permutation. Write F=Σ X^i f_i(Y,Z), and let m be the multiplicity of the linear factor X in the nonzero reduction F mod p (possibly zero). In particular f_m has at least one coefficient prime to p.

Define b=min_i(i+v_p(content f_i)), ignoring zero polynomials, so b≤m. The polynomial p^{-b}F(pU,Y,Z) is integral. Its reduction G(U) has coefficients in F_p[Y,Z], is nonzero and has degree ≤b in U. The last assertion uses that terms with i>b have a factor p left after division.

If b<p², consider u,v in {0,...,p−1}. The p² values uY+vZ are distinct in the field F_p(Y,Z). G cannot vanish at all of them. For a nonroot pair the restricted binary form F(p(uY+vZ),Y,Z) has p-content exactly b. Every integer value of that restriction is a value of F. Dividing by its content gives a primitive binary form of degree d, so by Schinzel's binary formula (Part I, Corollary 1),
   
    e ≤ b + v_p((p floor(d/(p+1)))!) ≤ m + v_p((p floor(d/(p+1)))!).

Removing any prime-to-p part of the content leaves the calculation unchanged. The nonroot condition in particular excludes a zero restriction. No finite-difference interpolation or special target-prime computation occurs here.

## Choosing the line

Among the N projective residue lines at least one has multiplicity at most floor(d/N)=p in F mod p: distinct linear forms are pairwise coprime, and the sum of their multiplicities is bounded by the degree. Thus b≤m≤p<p² on this line, without assuming any forced Moore reduction. Since floor(d/(p+1))=p², Legendre's formula gives v_p((p³)!)=p²+p+1. The preceding inequality gives e≤p+(p²+p+1)=K.

More generally, in any ternary degree d with floor(d/N)<p², the same proof gives
    
    v_p(D_{d,3}) ≤ v_p(D_{d,2}) + floor(d/N).

The proof uses only polynomial restriction and the published binary formula. At the Moore degree, equality can occur only if every projective residue line occurs with multiplicity exactly p in the reduction: otherwise a line of smaller multiplicity gives the strictly smaller ceiling K−1. The nonzero extremal reduction must therefore be a scalar multiple of the p-th power of the product of all N lines. This also gives the forced reduction without a projective multiplicity descent.

## Sanity checks

For p=2,3,5,7 the binary valuations are respectively 7,13,31,57 and adding p gives 9,16,36,64. These agree with the original Lean degree-14 theorem and the later explicit witnesses. The criterion b<p² is essential for this particular root-count argument and was checked before using it; no bound outside the stated general range is inferred. The key integer graph-perturbation result and the arbitrary-rank nonroot lemma are kernel-checked as exists_graph_small_content and exists_nonroot_linear_direction in Exploration/SchinzelGenericHyperplane.lean. Both use only propext, Classical.choice and Quot.sound. The line-count argument, variable changes and application of the binary theorem are combined on paper.

[Schinzel, On fixed divisors of forms in many variables, I, Corollary 1](https://doi.org/10.7146/math.scand.a-17104).

## Iterating the graph lift at arbitrary degree

For ambient rank r≥3 let N=(p^r−1)/(p−1), let q=p^(r−1) and m=floor(d/N).
Write A_r(d) for the maximum p-adic fixed-divisor exponent in rank r. On paper the same method yields

    A_r(d) ≤ A_(r−1)(d) + m + floor(m/q) + floor(m/q²) + ⋯.

Indeed work in the Gauss valuation ring of Q(Y_1,...,Y_(r−1)) at p (the residue field is F_p(Y_1,...,Y_(r−1))). For the first projective residue hyperplane write F in coordinates U,Y. Choose a residue hyperplane of multiplicity ≤m, which exists by degree counting. Substitute pV for U, take the valuation of its coefficient content b≤m, divide it out and reduce. The residue polynomial in V has degree ≤b by construction.

For an arbitrary current integral polynomial P(V) of unit content whose reduction has degree h, use as test values all q distinct residue linear forms L=sum(a_i Y_i). The sum of their root multiplicities in the residue polynomial is ≤h. Thus there is one with multiplicity h'≤floor(h/q), including zero multiplicity at any nonroot. Lift L to an integer linear form and substitute L+pV. The coefficient of V^j in the substituted polynomial is p^j times the j-th Hasse derivative evaluated at L. At j=h' this derivative is a unit. Thus the new content b'≤h', and after division the residue degree is ≤b'. Repeat until the residue degree is zero, then setting V=0 preserves the full attained content. The successive substitutions compose to an integer linear graph. The valuation of the resulting content is the sum of the contents removed, giving the bound. The restricted form is homogeneous in the Y_i and remains nonzero. Passing to its primitive part and applying the rank-(r−1) extremum finishes the proof. This extension is not formalized in Lean.

At fixed p,r the right-hand increment is asymptotic to dq/((q−1)N), with logarithmic rounding error. In particular its leading slope telescopes across ranks, since

    q/((q−1)N) = 1/(p^(r−1)−1) − 1/(p^r−1).

Summing from rank 2 recovers the known leading local slopes independently of the general-form multiplicity descent. The new finite inequality retains arithmetic fluctuations through the base-q digits of m.
