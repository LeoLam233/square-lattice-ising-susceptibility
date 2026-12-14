# Mixed Differential-Algebraic Independence of the Full Square-Lattice Ising Susceptibility

**Dehao Lin**, School of Physics, Sun Yat-sen University. [ORCID 0009-0001-4551-8490](https://orcid.org/0009-0001-4551-8490)

[PDF, 9 pages](mixed_ising_susceptibility.pdf) · [LaTeX source](mixed_ising_susceptibility.tex)

For each phase separately, Theorem 2 establishes algebraic independence of all mixed derivatives of the full reduced susceptibility $X$ over $\mathbb C(K_h,K_v)$. The low-temperature sum uses connected correlations. Theorem 1 gives the general criterion behind the proof. If a series in $r$ with coefficients in $\mathbb C(x)$ satisfies a nontrivial algebraic partial differential equation over $\mathbb C(r,x)$, the poles of its coefficients have only finitely many accumulation points.

## Relation to the boundary papers

For the radial derivation $V=K_h\partial_{K_h}+K_v\partial_{K_v}$, the highest-order terms of $V^n X$ include $K_h^n\partial_{K_h}^n X$. This derivative is absent from every earlier iterate. The triangular change of variables therefore gives algebraic independence of the radial iterates over the same two-variable field.

Restriction to a line $K_v=cK_h$ can destroy algebraic independence. The [anisotropic paper](../anisotropic-susceptibility-boundary-jets.pdf) proves differential transcendence along each fixed positive ratio by studying boundary singularities. The [isotropic paper](../isotropic-susceptibility.pdf) treats equal couplings in the variable $s=\sinh(2K)$.

## Two calculations

**Residue at a primitive root.** Let $\zeta$ have odd prime order $p$. The first contributing particle number divisible by $p$ is $L=p$ at high temperature and $L=2p$ at low temperature. Write $h_{\pm,n}(x)=[r^n]F_\pm(r,x)$ for the coefficient in the normalized series. At its first possible order $n=d_L^\pm$ from (11), equation (12) gives the following residue, with $m_L=L(L-1)/2$.

$$
\operatorname{Res}_{x=\zeta} h_{\pm,d_L^\pm}(x)
= -\frac{2\zeta}{L}\,4^{-m_L}
\left(\frac{2\zeta}{1-\zeta^2}\right)^{L^2}.
$$

Smaller sectors are regular at $\zeta$ and larger sectors begin at higher powers of $r$. The full coefficient therefore inherits the nonzero residue of a single sector.

**Decoupled chains.** At high temperature, as $r\to0$ at fixed $0<x<1$, we have $K_h\to0$ and $\tanh K_v\to x$. Equations (12) and (14) give

$$
X_+ \longrightarrow
\frac{1-x^2}{2x}\,\frac{2x}{(1-x)^2}
=\frac{1+x}{1-x}
=1+2\sum_{j\ge1}x^j,
$$

the correlation sum of a single chain, including the origin.

## Sources

- [Section 8 of the earlier manuscript](../alternative-proof/ising-susceptibility-reconstructed.pdf#page=31) gives the coefficient-pole argument and its application to the susceptibility.
- [Guttmann and Enting](https://doi.org/10.1103/PhysRevLett.76.344) studied partially resummed series. [Guttmann, §3](https://doi.org/10.1016/S0012-365X(99)00262-9) related the first poles at roots of unity to odd-particle contributions.
- [Orrick, Nickel, Guttmann and Perk](https://arxiv.org/pdf/cond-mat/0103074) give the two-phase normalization in (1.9)–(1.10) and the particle integrals in (3.13)–(3.20).
- [Bousquet-Mélou and Rechnitzer, Lemma 9](https://doi.org/10.1016/S0012-365X(02)00352-7) give the pole criterion for D-finite series. [Li, Li, Qi and Sun, §2.4 and Lemma 2.3](https://arxiv.org/pdf/2612.02396v1) use a related linearization and derivative count for the three-dimensional Ising pressure.

## Authorship and AI disclosure

Dehao Lin directed the research and set the scope of the paper. OpenAI Codex assisted with proof reconstruction, reference checking, and manuscript preparation.

[Repository overview](../README.md) · [Citation](../docs/CITATION.md#papers)
