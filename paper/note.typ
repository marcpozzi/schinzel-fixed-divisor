#set document(title: "A counterexample to Schinzel’s splitting conjecture for fixed divisors", author: "Marcos Pozzi")
#set page(paper: "us-letter", margin: (x: 1.1in, y: 0.82in), numbering: "1")
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.59em)
#let repo = "https://github.com/marcpozzi/schinzel-fixed-divisor/tree/9fe0162a1dc1b93e5834270331ef33e6e312e089"
#align(center)[#text(18pt)[A counterexample to Schinzel’s splitting conjecture\ for fixed divisors] #v(5pt)
#text(13pt)[Marcos Pozzi]\ 10 December 2026]
#v(7pt)
The _fixed divisor_ of an integral form $F$ is $delta(F)=gcd{F(x): x in ZZ^r}$. A form is primitive if its coefficients have gcd one. Write $D_(d,r)$ for the greatest fixed divisor of a primitive degree-$d$ form in $r$ variables, and $D^1_(d,r)$ for the greatest among products of integral linear forms. Schinzel conjectured equality for every $d,r$ [1, 2].

*Theorem.* _There is a primitive ternary form of degree fourteen with fixed divisor_ $512$. _Every primitive product of fourteen ternary linear forms takes an integer value indivisible by_ $512$. _The exact maxima are_
$ D_(14,3) = 1 thin 037 thin 836 thin 800, quad D^1_(14,3) = 518 thin 918 thin 400. $

_The witness at two._ Put $A=x+y+z$, $B=x y+y z+z x$, $C=x y z$. Take $F=A(A B-C)Q$, where
$ Q &= A C^2 (A B-C) - 24 A^7 C + 160 B^5 - 168 A^2 B^4 \
&quad + 26 A^4 C^2 + 160 A^6 B^2 + 2 A^3 B^2 C - 8 A^5 B C . $
The coefficients of $x^11 y^3$ and $x^8 y^4 z^2$ are $160$ and $157161$, which are coprime. Direct evaluation gives gcd $512$ on the $680$ nonnegative triples of coordinate sum at most $14$. These values determine every coefficient in the binomial basis by integral finite differences. Since binomial polynomials take integer values on all integers, the same gcd holds on $ZZ^3$.

_The split obstruction._ Suppose a primitive product of fourteen linear forms were always divisible by $2^9$. Write $n_i$ for their coefficient vectors. Each has a nonzero reduction modulo two, since an even factor would give an even product coefficientwise. Call a factor a _hit at level_ $j$ if $2^j$ divides its value. The sum of the hit counts is the exponent of two in a nonzero product. On lifting $X$ to $X+2^j v$, for $v in bb(F)_2^3$, each current hit survives for exactly half the directions, by the linear equation
$ (n_i dot X)/2^j + n_i dot v equiv 0 mod 2. $
Some lift therefore retains at most half the hits. Starting at a nonzero parity class with at most five hits would give successive counts bounded by $5,2,1,0$, totaling at most eight. Each of the seven nonzero classes must thus have at least six hits. Each factor hits three classes, so all seven have exactly six. On the three points of a single Fano line the counts sum to $18$. A factor defining that line contributes three and every other factor contributes one. Thus $18=14+2m$, and each line occurs with multiplicity $m=2$.

#pagebreak()
_The obstruction modulo four and eight._ Fix a nonzero parity point $x$. Its six even factors come in three pairs, one for each incident line. Within a pair the two equations for surviving modulo four have the same slope. Call the pair _tied_ at $x$ if they coincide. A tied pair contributes either zero or two hits on a lift. An untied pair contributes one. The three slopes are distinct, so conditions on any two slopes can be prescribed independently.

If exactly two pairs are tied, choose a lift missing both. Only one factor survives modulo four, and the next lift can miss it. If exactly one pair is tied, miss it. The two surviving factors have distinct slopes, so the next lift can miss both simultaneously. Either case gives at most $6+2=8$ hits in total. Thus each point has zero or three tied pairs.

For a pair with normals $u,w$ reducing to $a$, the tie condition at a point on its line is $((u-w)/2) dot x equiv 0 mod 2$. On the two-dimensional space $a^perp$ this linear functional vanishes at either one or all three nonzero points. If every line had only one tie, the number of incident ties would be seven. Counted by points it is a multiple of three. Hence some pair is tied along its entire line. For that pair $(u-w)/2$ reduces to zero or $a$, so after changing the sign of $w$ if necessary we have $u equiv w mod 4$.

Choose a nonzero $x in a^perp$ orthogonal modulo two to $(u-w)/4$. All three pairs at $x$ are tied. Choose a lift $X$ missing the other two pairs modulo four. The chosen pair must survive, since otherwise the product has valuation six. Its two equations on the next lift coincide because $((u-w)/4) dot X$ is even. Choose a lift missing both modulo eight. The successive hit counts are now $6,2,0$, contradicting the assumed ninth power of two.

_Exact maxima._ The displayed polynomial witnesses the obstruction at two. To attain the two global maxima, the certificates in [3] combine local witnesses coefficientwise by the Chinese remainder theorem, using the individual linear factors in the split case. Both maxima have odd part $3^4 dot 5^2 dot 7 dot 11 dot 13$. Their powers of two are respectively $2^9$ and $2^8$. The formal proof in [3] supplies the upper bounds and verifies attainment.

#text(size: 9.5pt)[_Verification and acknowledgment._ In [3], run `lake build Schinzel` with Lean 4.36.0 and the pinned Mathlib revision. The entry point prints the axioms for `schinzel_degreeFourteen_exact_maxima`. OpenAI Codex (Sol) assisted with discovery and formalization. Gemini and Claude reviewed an earlier draft.]
#align(center)[#smallcaps[References]]
#set text(size: 9.5pt)
#block(spacing: 3pt)[[1] A. Schinzel, #link("https://doi.org/10.7146/math.scand.a-17104")[On fixed divisors of forms in many variables, I]. _Math. Scand._ *114* (2014), 161–184.]
#block(spacing: 3pt)[[2] D. Prasad, K. Rajkumar and A. S. Reddy, #link("https://doi.org/10.5802/cml.54")[A survey on fixed divisors]. _Confluentes Math._ *11* (2019), 29–52, Conjecture 4.3.]
#block(spacing: 3pt)[[3] M. Pozzi, #link(repo)[Schinzel fixed-divisor proof and certificates], GitHub, revision `9fe0162`.]
