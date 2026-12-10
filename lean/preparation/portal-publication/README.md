# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Badhani–Das conjecture on conditional min-entropy of noisy unitaries with qubit conditioning

## Original statement

    Let $d\ge 1$ be an integer, with $A'=A=\mathbb{C}^d$ and $B'=B=\mathbb{C}^2$. For a unitary $U$ on $A\otimes B$ and a real $p\in[0,1]$, define the channel obtained by adding white noise.
    $$
    \mathcal N_p(Z)=p\,\operatorname{tr}(Z)\frac{I_{AB}}{2d}+(1-p)\,UZU^\dagger.
    $$
    
    Let $\Phi^{\mathcal N_p}$ be its normalized Choi state, with reference systems $R_A\simeq A'$ and $R_B\simeq B'$. Does the conditional channel min-entropy attain the Choi-state upper bound for every such $d$, $U$, and $p$?
    $$
    S_\infty[A\mid B]_{\mathcal N_p}=S_\infty(R_AA\mid R_BB)_{\Phi^{\mathcal N_p}}-\log_2 d.
    $$

## Source or original work

    Himanshu Badhani and Siddhartha Das, Conditional channel entropy sets fundamental limits on thermodynamic quantum information processing, arXiv:2604.01217v2 (23 June 2026), DOI 10.48550/arXiv.2604.01217. § VI.A, p. 31, the final paragraph after Proposition 10 and its proof. The conjecture extends (166) to the white-noise mixture defined there.

## Definitions and assumptions

    Use the unnormalized Choi operator of $\mathcal M$, where $R$ is a copy of the input space and the sum is over an orthonormal input basis.
    $$
    \Gamma^{\mathcal M}=(\operatorname{id}_R\otimes\mathcal M)(|\Omega\rangle\langle\Omega|),\qquad |\Omega\rangle=\sum_i |i\rangle_R\otimes |i\rangle_{\mathrm{in}}.
    $$
    Thus $\Phi^{\mathcal N_p}=\Gamma^{\mathcal N_p}/(2d)$. Order the factors as $(R_A,A),(R_B,B)$. In the positive semidefinite order use
    $$
    D_{\max}(\rho\Vert\sigma)=\log_2\inf\{t\ge0:\rho\le t\sigma\},
    $$
    with value $+\infty$ when there is no feasible $t$.
    
    The channel entropy in equation (67) optimizes over completely positive, trace-preserving maps from $B'$ to $B$. It uses the unnormalized Choi operators of both channels.
    $$
    S_\infty[A\mid B]_{\mathcal N_p}=-\inf_{\mathcal Q\in\operatorname{Ch}(B',B)}D_{\max}\bigl(\Gamma^{\mathcal N_p}\Vert I_{R_AA}\otimes\Gamma^{\mathcal Q}\bigr).
    $$
    The state entropy optimizes over all positive semidefinite trace-one matrices on $R_B\otimes B$.
    $$
    S_\infty(R_AA\mid R_BB)_{\Phi^{\mathcal N_p}}=-\inf_{\sigma\in\operatorname{St}(R_BB)}D_{\max}\bigl(\Phi^{\mathcal N_p}\Vert I_{R_AA}\otimes\sigma\bigr).
    $$
