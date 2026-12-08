# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A396798: The seventh compositional iterate modulo 8

## Original statement

    Let $A\in\mathbb Z[[x]]$ have zero constant coefficient and satisfy
    $$
    A=x+A^{\circ4}A^{\circ5}.
    $$
    Write $A^{\circ0}=x$ and $A^{\circ(k+1)}=A^{\circ k}\circ A$ for formal composition. The product on the right is ordinary multiplication of formal power series.
    
    Show that for every integer $n\ge 2$, the residue of $[x^n]A^{\circ7}$ modulo $8$ is $7,1,3,5$ according as $(n-2)\bmod 4$ is $0,1,2,3$, respectively.

## Source or original work

    Paul D. Hanna posed this conjecture in June 2026 in OEIS A396798. OEIS A396798, %C line beginning “Conjecture: [x^n] A^7(x)”, %F introduction and formula (1.a), and %A (June 16, 2026). Dev D. Goyal proved the stated seventh-iterate block in Corollary 3.2 of The iterates of a self-referential power series modulo 8 (October 2026).

## Definitions and assumptions

    The coefficient ring is the integers, the series has zero constant coefficient, and n ranges over the natural numbers with n > 1. The equation determines a unique such series by successive coefficients and forces its linear coefficient to be 1.
