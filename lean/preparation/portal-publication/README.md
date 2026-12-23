# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The signed determinant of the Krawtchouk matrix

## Original statement

    For a nonnegative integer $n$, let $K_n$ be the integer matrix with rows and columns numbered from $0$ to $n-1$. Its entry in row $i$ and column $j$ is the coefficient of $x^i$ in
    $$(1+x)^{n-1-j}(1-x)^j.$$
    Use the empty matrix when $n=0$.
    
    For every integer $n\ge 0$, the determinant is
    $$\det K_n=(-2)^{n(n-1)/2}.$$

## Source or original work

    Stefano Spezia records this identity using Wolfdieter Lang's sign sequence and N. J. A. Sloane's power sequence. In 2019 Nicolas Nagel recorded the positive determinant for the transpose with the row order reversed in A006125.

## Definitions and assumptions

    Columns occur in increasing order of $j$. The empty determinant is $1$.
