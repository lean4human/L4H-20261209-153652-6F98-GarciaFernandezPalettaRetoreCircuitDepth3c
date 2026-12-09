# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    García Fernández–Paletta–Retore Conjecture 3c on open-boundary circuit depth

## Original statement

    Let $m\ge 2$, $N=3m-2$ and $1\le r\le m-1$. On an open chain with sites $1,\ldots,N$, place $m-1$ copies of $-\kappa$ and $r$ copies of $\rho$, with $+\kappa$ at all remaining sites. Take one period from the double-row transfer matrix at $\kappa$.
    
    Conjecture 3c states that placing $-\kappa$ at $3,6,\ldots,N-1$ and $\rho$ at $2,5,\ldots,3r-1$ attains the minimum depth, equal to four. Show that the prescribed placement admits a four-layer schedule and that every schedule for any admissible placement with these counts uses at least four layers.

## Source or original work

    Miguel García Fernández, Chiara Paletta and Ana L. Retore, Open-boundary integrable quantum circuits with different geometries, arXiv:2607.02093v1 (2 July 2026). DOI 10.48550/arXiv.2607.02093. arXiv:2607.02093v1, §3.3.1, Conjecture 3c and Eq. (77), printed and PDF p. 26. The common product is discussed at Eq. (78). The four-layer value is stated on pp. 23 and 27–28, with the N = 10 examples in Fig. 17 on p. 28.

## Definitions and assumptions

    The three inhomogeneities $+\kappa,-\kappa,\rho$ are distinct, and $\rho$ is excluded at site $N$ as in Eq. (71). Use the fundamental gate occurrences of Lemmas 1 and 2 after removing the scalar identity factors from regularity. Write $\theta_i$ for the inhomogeneity at site $i$. For bonds $(i,i+1)$ with $1\le i<N$, the first product $A$ lists in decreasing $i$ the $U$ gate for $\theta_i=-\kappa$ or the $V$ gate for $\theta_i=\rho$. The second product $B$ lists in increasing $i$ the $U$ gate for $\theta_i=+\kappa$ or the $W$ gate for $\theta_i=\rho$. Here $U=\check R(\kappa,-\kappa)$, $V=\check R(\kappa,\rho)$ and $W=\check R(\rho,-\kappa)$.
    
    With the endpoint gates $K^R_1$ at site $1$ and $\widetilde K^L_N$ at site $N$, the product is $A K^R_1 B\widetilde K^L_N$ when $\theta_N=+\kappa$ and $\widetilde K^L_N A K^R_1 B$ when $\theta_N=-\kappa$. A schedule assigns each occurrence to a layer. Two gates sharing a site must occupy distinct layers in the same relative order as in the product. The rightmost layer acts first. The Lean model records each gate by its support and its position in this product.
