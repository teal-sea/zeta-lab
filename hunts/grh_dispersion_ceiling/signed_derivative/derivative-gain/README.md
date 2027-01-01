# The signed derivative calculation: what actually cancels?

**30 December 2026. Exploratory research note.** The most striking cancellation in the first run was built into the formula. Once we removed it, the two divisor groups at the largest height had the same sign. The calculation did narrow the remaining problem and rule out one proposed shortcut. **It did not establish the 75% target or improve the proportion of simple zeros.**

## Why we did this

At a repeated zero $\rho$ of the Riemann zeta function, $\zeta'(\rho)$ is exactly zero. We use a short weighted sum $B_\theta$ of length $T^\theta$ to normalize the derivative, and count zero labels with multiplicity. For $L=\log(T/(2\pi))$, $Y_\theta=6\theta\zeta'(\rho)B_\theta(\rho)/[(1+\theta)^3L]$, the score $1-E|1-Y_\theta|^2$ is at most the simple-label fraction. A multiple label scores zero, and no label can score more than one.

The short calculation at exponent 0.49 and the desired increase of 0.053 would put the score above 0.75. But [Bui and Heath-Brown](https://arxiv.org/pdf/1302.5018v1) work below exponent 0.50. We investigated the highest range of character conductors in one signed error term at 0.60, not a proven extension of their theorem. Here $q$ indexes the conductor, $m$ the coefficient and $d$ a divisor of $q$. The range is $T^{3/5}/2<q\le T^{3/5}$. Call the signed sum in that range $S$. We need its negative part to be negligible relative to $TL^3$ or have an explicit tolerable cost. Other ranges and errors would still remain.

## What the runs showed

At $T=4096$, the two columns below came from splitting **the same projection**. They are not the two derivative moments.

| Decomposition | Divisor $d=q$ | All proper divisors | Sum |
|---|---:|---:|---:|
| Original | −14,148.67409 | +14,165.21198 | +16.53789 |
| After subtracting the exact residue means | +4.94814 | +11.58976 | +16.53789 |

For each squarefree $q>1$, the $\varphi(d)$-weighted mean of a divisor term over the invertible residue classes is the Möbius value $\mu(d)$. The unit mean of the cosine alone is $\mu(d)/\varphi(d)$. The weighted means add to zero; the unit means do not. The opposite offsets therefore cancel for **any** input coefficients, before studying zeta. Removing them does not force the remaining numbers to be small. The [centering calculation](centering/README.md) checked 618 divisor means and separated even conductors, whose full projection vanishes identically.

The original six heights doubled each time. The sign alternated and the normalized magnitude declined each time. **One extra height broke both patterns.**

| Height $T$ | $S/(TL^3)$ |
|---:|---:|
| 128 | −0.00178066436 |
| 256 | +0.00108861891 |
| 512 | −0.00011381542 |
| 1024 | +0.00009778651 |
| 2048 | −0.00003065215 |
| **3072, added control** | **−0.00003563925** |
| 4096 | +0.00001483944 |

The magnitude rose 16.27% from 2048 to 3072. No meaningful opposite signs were found between the two weighted moment coefficients at the same $m$ across the seven tests. That is a finite observation, not a universal sign law. After summation at 4096, coefficient indices $m$ with exactly two prime factors counted with multiplicity contributed −36.90060; the rest contributed +53.43849. This is measured cancellation, not an identity. It is different from splitting **conductors** $q$ by their number of factors in the [original diagnostic](finite/README.md).

## What the analysis gives

1. [Long logarithmic factors](Reduction.md). In the exact primitive sum, representations with a standalone logarithmic variable larger than $T^{13/20}$ have total contribution $O(T^{39/40})$. This removes some factorizations of a given $m$, not necessarily the whole integer.
2. [Smaller divisors](small-divisors/README.md). For any fixed $B\ge0$, the range $d\le T^{3/10}/(\log T)^{B+20}$ contributes $O_B(T/(\log T)^B)$ with the original sharp endpoints, including for the coefficient left by the first step. The constants can be ineffective. Even for $B=0$ that cutoff is below one at every measured height. The finite examples do not test this asymptotic conclusion.
3. [The remaining signed expression](Centered-residual.md). The constant offsets can also be removed after the cut. This leaves an explicit pairing of the truncated arithmetic coefficients with a centered oscillatory weight on the larger divisors.
4. [What fails](Norm-obstruction.md). Apply Cauchy-Schwarz once to that entire pairing and divide its upper bound by the target scale $TL^3$. The ratio grows at least as fast as a positive constant times $T^{3/10}/(\log T)^{3/2}$. Bounding those two global norms more accurately cannot fix that comparison. This does not preclude all separate moment estimates or all uses of Cauchy-Schwarz, and it is not a lower bound for the signed sum.

## Decision

Stop trying to obtain the saving from the size of the two vectors alone. The most useful remaining test is a signed average over the larger divisors **with the coefficient still attached**. A clean starting case is $m=ps$ with $T^{3/10}<p\le T^{1/2}$ and $s$ prime in the height window. After the long-factor cut only $-L\log p\log s$ survives there. The second moment cannot help on these integers. This makes the case a direct test of cancellation from the residue phases. Success there would handle only that contribution; failure of a particular bound would not disprove the overall conjecture.

These are working mathematical derivations with reproducible finite checks, not independent analytic review. The computations evaluate arithmetic sums in binary64, not zeros at the listed heights. No numerical decay rate is inferred. Code, deliberately changed controls, captured outputs and command receipts are included in the linked directories. The scripts use one CPU and system Python with NumPy for the finite experiment. The smaller-divisor checker uses only the standard library.
