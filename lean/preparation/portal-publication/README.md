# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Benfield and Lippard’s Question 4.32 on Pisano zero counts at a least common multiple

## Original statement

    Let $F_{K,0}=0$, $F_{K,1}=1$, and $F_{K,j+2}=K F_{K,j+1}+F_{K,j}$. For a positive modulus $d$, let $\pi_K(d)$ be the first positive return time of $(F_{K,j},F_{K,j+1})$ to $(0,1)$ modulo $d$. Let $\alpha_K(d)$ be the first positive index at which $F_{K,j}$ is zero modulo $d$, and let $\omega_K(d)$ count the zero residues at indices $0\le j<\pi_K(d)$.
    
    Benfield and Lippard ask when $\omega_K(\operatorname{lcm}(m,n))=1$ for even $K$ and at least one of $m,n$ even, assuming $\omega_K(m)=1$ and $\omega_K(n)\in\{2,4\}$. The exact answer is
    $$
    \omega_K(\operatorname{lcm}(m,n))=1
    \quad\Longleftrightarrow\quad
    v_2(\alpha_K(n))+v_2(\omega_K(n))\le v_2(\alpha_K(m)).
    $$
    Here $v_2(t)$ is the exponent of two in the positive integer $t$. The required valuation at $m$ is at least one above that at $n$ when $\omega_K(n)=2$, and at least two above it when $\omega_K(n)=4$. Equality at the threshold is included.

## Source or original work

    Brennan Benfield and Oliver Lippard, Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers, arXiv:2407.20048v2, 30 January 2025. Section 4.2, printed page 14, Question 4.32.

## Definitions and assumptions

    The parameter $K$ is an even integer. The moduli $m$ and $n$ are positive integers and at least one is even. They may share a factor. The two input zero counts are $\omega_K(m)=1$ and $\omega_K(n)\in\{2,4\}$. At modulus one the period, rank, and zero count are all one.
