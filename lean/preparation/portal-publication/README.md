# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hughes’s Iteration-Depth No-Gap Conjecture

## Original statement

    Let $\Sigma$ be an alphabet and $A,B\subseteq\Sigma^*$ be arbitrary languages. For a language $C\subseteq\Sigma^*$ and a positive integer $k$, define $A\mathbin{\triangleleft_k}C$ to consist of the words $x_1y_1\cdots x_ky_kx_{k+1}$ with $y_1\cdots y_k\in A$, $x_1\cdots x_{k+1}\in C$, and all factors in $\Sigma^*$. For each fixed $k\ge 1$, put
    $$
    B^{(k)}_0=B,\qquad B^{(k)}_{m+1}=A\mathbin{\triangleleft_k}B^{(k)}_m.
    $$
    For each word $w$ that occurs at some stage for some positive degree, define its minimum iteration depth and the spectrum of those depths by
    $$
    i_{A,B}(w)=\min\{m\ge 0\mid \exists k\ge 1,\ w\in B^{(k)}_m\},\qquad
    I(A,B)=\{i_{A,B}(w)\mid w\in\textstyle\bigcup_{k\ge 1,\,m\ge 0} B^{(k)}_m\}.
    $$
    Does $r\in I(A,B)$ imply $\{0,\ldots,r\}\subseteq I(A,B)$ for every $r\ge 0$?

## Source or original work

    Charles E. Hughes, Undecidability of Adjacent Equality for Insertion, Shuffle, and Crossover Language Operations, arXiv:2608.27755v1 (2026). §10, p. 8, Conjecture (Iteration-Depth No-Gap Conjecture), with the definition of the spectrum on p. 7. https://arxiv.org/pdf/2608.27755v1#page=8

## Definitions and assumptions

    Every factor may be the empty word. Each iteration uses a single positive degree for all its stages. The minimum is taken over the stages of all positive degrees. Hughes uses a finite alphabet. The Lean target allows any alphabet.
