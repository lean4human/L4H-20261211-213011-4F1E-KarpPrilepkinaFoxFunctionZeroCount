# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Karp–Prilepkina Fox H-Function Zero-Count Conjecture

## Original statement

    Let $p,q\ge1$ be integers. Let $A,a\in\mathbb R^p$ and $B,b\in\mathbb R^q$ with $A_i>0$ and $a_i\ge0$ for every $i$, and $B_j>0$ and $b_j\ge0$ for every $j$. Define
    
    $$
    \mu=\sum_{j=1}^q b_j-\sum_{i=1}^p a_i+\frac{p-q}{2},
    \qquad
    \rho=\frac{\prod_{i=1}^p A_i^{A_i}}{\prod_{j=1}^q B_j^{B_j}}.
    $$
    
    Assume $\sum_{i=1}^p A_i=\sum_{j=1}^q B_j$, $\mu\ge0$ and $\rho\le1$.
    
    For $0<x<\rho$, define the Fox H-function by the Mellin–Barnes integral
    
    $$
    H(x)=H_{q,p}^{p,0}\!\left(x\,\middle|\,
    \begin{matrix}(B,b)\\(A,a)\end{matrix}\right)
    =\frac{1}{2\pi\mathrm{i}}\int_L x^{-s}
     \frac{\prod_{i=1}^p\Gamma(A_i s+a_i)}{\prod_{j=1}^q\Gamma(B_j s+b_j)}\,ds.
    $$
    
    For $\mu>0$, take $L$ to be the upward line $\operatorname{Re}s=1$, using the limit of the contour integrals truncated at heights $-R$ and $R$. For $\mu=0$, take the left loop from $-\infty-\mathrm{i}$ to $1-\mathrm{i}$, up to $1+\mathrm{i}$, and back to $-\infty+\mathrm{i}$. This loop encloses the poles of the integrand.
    
    For $0<t<1$, define the control function by
    
    $$
    Q(t)=\sum_{i=1}^p \frac{t^{a_i/A_i}}{1-t^{1/A_i}}
    -\sum_{j=1}^q \frac{t^{b_j/B_j}}{1-t^{1/B_j}}.
    $$
    
    The conjecture asserts the following inequality for every choice of the parameters satisfying the given assumptions. Each count is the cardinality of a set of distinct zeros, with an infinite zero set assigned an infinite count.
    
    $$
    \#\{x\in(0,\rho): H(x)=0\}
    \;\le\;
    \#\{t\in(0,1): Q(t)=0\}.
    $$

## Source or original work

    Section Four, printed page Seventeen, Conjecture Three, in the arXiv revision dated April 17, 2015.

## Definitions and assumptions

    Let $p,q\ge1$ be integers. Let $A,a\in\mathbb R^p$ and $B,b\in\mathbb R^q$ with $A_i>0$ and $a_i\ge0$ for every $i$, and $B_j>0$ and $b_j\ge0$ for every $j$. Define
    
    $$
    \mu=\sum_{j=1}^q b_j-\sum_{i=1}^p a_i+\frac{p-q}{2},
    \qquad
    \rho=\frac{\prod_{i=1}^p A_i^{A_i}}{\prod_{j=1}^q B_j^{B_j}}.
    $$
    
    Assume $\sum_{i=1}^p A_i=\sum_{j=1}^q B_j$, $\mu\ge0$ and $\rho\le1$.
