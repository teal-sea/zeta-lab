# What the signed prime-pair test asks

This work continues the [signed derivative calculation](../derivative-gain/README.md). The objective is a one-sided estimate, or a genuine reduction of the range and a measurement of the remaining obstruction. No new simple-zero percentage follows from a single subfamily.

## The actual sum

Use $L=\log T$, $\ell=\log(T/(2\pi))$, $Y=T^{3/5}$, $X=YT$, and $b(q)=\mu(q)(1-5u/3)(1+u)$ with $u=\log q/L$. Let $q=dr$ run over squarefree conductors in $(Y/2,Y]$ and their divisor decompositions. Let $p,s$ be primes, $T^{3/10}<p\le T^{1/2}$ and $qT/(2\pi)<ps\le qT/\pi$, with $(ps,q)=1$. For large $T$ we have $s\gg T^{11/10}>Y$; the numerical test explicitly imposes $s>T^{13/20}$ and $s>p$. Thus the remaining coefficient after the earlier long-factor removal is precisely $-\ell\log p\log s$, not twice that value. The term from the second moment is zero on this family.

For any set of triples $(p,d,r)$, take the indicated part of

$$-\ell\sum_{p,d,r}\frac{b(dr)\log p}{dr\varphi(r)}\sum_s (\log s)\left(\cos(2\pi ps\bar r/d)-\frac{\mu(d)}{\varphi(d)}\right).$$

Here $\bar r$ is the inverse modulo $d$; at $d=1$ the bracket is zero. This uses the direct additive phase of the primitive projection, not the inverse of $ps$ modulo $d$. For complete sums the even squarefree conductors vanish. For a selected band they need not vanish. The constant in parentheses removes the exact mean over units, not an observed average.

## Decision standard

The relevant scale is $T\ell^3$. For the prime-pair calculation, keep the bound on an individual dyadic block distinct from what it costs to sum all blocks. The wider zeta question concerns the negative part of the full signed sum, not a sum of negative parts. A large estimate from Cauchy-Schwarz cannot establish a lower bound for the signed quantity. A comparison with independently rotated phases is a diagnostic, not a model theorem.

The candidate transition is $d=\sqrt{pY}$. With $p\asymp P,d\asymp D,r\asymp R=Y/D$, a given $d$ has about $PR$ candidate pairs before prime and coprimality restrictions. Their ratio frequencies lie in at most $O(D)$ residue classes. The transition $PR\asymp D$ is about counting and spacing, not a conjectured sign change. Two independent integrations test the dense range via characters and the edge via spacing and maximal Fourier estimates. Work beyond the transition must keep the actual arithmetic weights. The test with exact finite windows splits at $\sqrt Y$ and $\sqrt{pY}$ and is not an experiment on $d\le\sqrt{pY}$ times a growing logarithm.
