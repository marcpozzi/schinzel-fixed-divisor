#set document(title: "A counterexample to Schinzel’s fixed-divisor conjecture", author: "Marcos Pozzi")
#set page(paper: "us-letter", margin: (x: 1.32in, top: 1.03in, bottom: 0.9in))
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.63em)
#align(center)[
  #text(19pt)[A counterexample to Schinzel’s\ fixed-divisor conjecture]
  #v(8pt)
  #text(13pt)[Marcos Pozzi]\
  #text(10pt)[10 December 2026]
]
#v(12pt)
For a primitive integral homogeneous polynomial $F$ in $r$ variables, its _fixed divisor_ is the greatest common divisor of its values on $ZZ^r$. Write $D_(d,r)$ for the largest fixed divisor among such forms of degree $d$, and $D^1_(d,r)$ for the largest among those that split into integral linear factors. Schinzel conjectured that these numbers always coincide [1, 2].

*Theorem.* _In degree fourteen and three variables,_
$ D_(14,3) = 1 thin 037 thin 836 thin 800
  = 2 D^1_(14,3). $

_The witness._ Put $A=x+y+z$, $B=x y+y z+z x$, and $C=x y z$. Define the primitive ternary form $F=A(A B-C) Q$, where
$
 Q &= A C^2 (A B-C) - 24 A^7 C + 160 B^5 - 168 A^2 B^4 \
   &quad + 26 A^4 C^2 + 160 A^6 B^2 + 2 A^3 B^2 C - 8 A^5 B C .
$
Every integer value of $F$ is divisible by $512$. Indeed, this holds on the $680$ nonnegative triples with $x+y+z<=14$. Finite differences on that simplex give all coefficients in the integer-valued binomial basis, so the divisibility extends to every integer triple. For primitive products of linear forms, an incidence argument on the Fano plane shows that the largest attainable power of two is $256$. The two maxima have the same odd part.

#v(4pt)
#text(size: 9.5pt)[_Acknowledgment._ OpenAI Codex (Sol) assisted in finding the witness and developing the formal proof. The Lean 4 kernel checked the exact maxima.]

#v(7pt)
#align(center)[#smallcaps[References]]
#set text(size: 9.5pt)
#block(spacing: 5pt)[[1] A. Schinzel, #link("https://doi.org/10.7146/math.scand.a-17104")[On fixed divisors of forms in many variables, I]. _Math. Scand._ *114* (2014), 161–184.]
#block(spacing: 5pt)[[2] D. Prasad, K. Rajkumar and A. S. Reddy, #link("https://doi.org/10.5802/cml.54")[A survey on fixed divisors]. _Confluentes Math._ *11* (2019), 29–52, Conjecture 4.3.]
