# Real-temperature theorems and their sources

The [theorem table](external-inputs.tsv) gives the original statements, their literature sources and the Lean terms that prove them. The terms use the namespace `LinIsing.UISDC`. Row numbers in `current_rows` refer to the [manuscript passages](PASSAGES.md). The [applications](../verification/applied.tsv) show how the proofs enter the physical results.

## The real spin expansion

Let $S=\sinh(2K_x)$, $T=\sinh(2K_y)$, $p=ST$, and $B=T/S$. On periodic rectangles the transfer length tends to infinity at fixed transverse circumference, followed by the even-circumference limit. At fixed site $(a,b)$ the scalar terms carry $e^{-|a|\sum_i\gamma_i}\cos(b\sum_iq_i)$. The normalization gives $B^{N/2}$ from the one-body weights and $B^{N(N-1)/2}$ from the pairs. Their product is $B^{N^2/2}$. High temperature selects positive odd particle numbers. At low temperature, subtraction of the vacuum leaves the positive even terms.

Orrick et al. give the plane scalar expansion at unit particle fugacity in (4.1)–(4.2), with the angular normalization in (3.14)–(3.20). Bugrij and Lisovyy give the cylinder weights and vacuum corrections in (18), (20), (22), (24)–(25) and (35)–(39). The finite spin matrix elements are in Iorgov and Lisovyy, Theorem 6.1 and Remark 6.2. Section 4.3 of the [anisotropic paper](../../anisotropic-susceptibility-boundary-jets.pdf) passes from finite grids to the plane integrals using the spectral gap. The [Lean derivation](../../lean/anisotropic/IsingCommon/RealExpansion.lean) proves both summability and convergence in particle order. The isotropic proof uses the expansion at equal couplings. [Orrick et al.](https://arxiv.org/pdf/cond-mat/0103074#page=19) · [Bugrij–Lisovyy](https://arxiv.org/pdf/0708.3643) · [Iorgov–Lisovyy](https://arxiv.org/pdf/1012.2856)

## The isotropic boundary condition

For $K_x=K_y>0$, Benettin, Gallavotti, Jona-Lasinio and Stella give equality of periodic, open and plus expectation values for the two-spin observable in (1.6), with the plus-box limit in (3.1)–(3.2). This applies to each fixed displacement. The row-specific calculation (3.3) alone covers a smaller class of pairs. Equations (1.1), (1.4)–(1.6) and (3.5) identify the nonnegative plus mean and its high-temperature zero. Together with the spin expansion, these boundary values determine the site correlations. The zero-field plus mean also enters the field derivative. [Benettin et al., published article](https://doi.org/10.1007/BF01646687) · [Authors’ copy](https://ipparco.roma1.infn.it/pagine/deposito/1967-1979/onsageryang.pdf)

## The anisotropic boundary condition

In a periodic rectangle containing a fixed square and the adjoining layer, decreasing the crossing bonds to zero gives the square free correlation as a lower bound. Increasing positive fields on the complement to infinity gives the square plus correlation as an upper bound. Both comparisons concern even two-spin observables at zero field in the inner square. The finite GKS comparison used in Lean is this specialization to the displayed rectangles. The two rectangle limits and then the box limit preserve the bounds. [Kelly–Sherman](https://doi.org/10.1063/1.1664600)

The free and plus box limits each give a translation-invariant Gibbs state for all displacements. The plus mean is nonnegative. Its clustering along the transfer axis can be read from extremality, and §4.3 gives the direct conditional-expectation estimate. The same finite monotonicity argument applies to positive edge strengths depending on direction. The [box-state theorem](../../lean/anisotropic/IsingCommon/StateClosure.lean#L64) establishes these facts for positive horizontal and vertical couplings. [Friedli–Velenik, Theorem 3.17 and Chapter 6](https://www.unige.ch/~velenik/smbook/) · [Publisher](https://doi.org/10.1017/9781316882603)

Raoufi's theorem applies to the subgroup of translations on the amenable square lattice. The directional bonds are symmetric, translation-invariant, summable and irreducible. The free state is a mixture of the plus and minus states with the same mixing coefficient at every site. Spin reversal preserves each two-spin observable, so the upper and lower bounds agree. The axial limit of the plane correlation determines the plus mean as the nonnegative square root of that limit. [Raoufi, Theorem 1 in the arXiv version](https://arxiv.org/abs/1710.07608)

## Field derivatives

Theorem 1.5 of Camia, Garban and Newman gives the finite-graph GHS third-derivative inequality for nonnegative ferromagnetic strengths and site-dependent nonnegative fields. Finite labelled graphs and finite plus boxes are derived specializations. Pinning fields used to obtain the upper bound lie in this nonnegative domain. Both manuscripts differentiate a finite local tilt to get the lower right bound and use the convergent sum of zero-field covariances to exhaust the lattice. The factor $\beta$ corresponds to a field in energy units. At high temperature, spin reversal exchanges the boundary conditions and stochastic order at signed fields gives the left-hand estimate. The low-temperature response uses the right derivative. [Camia–Garban–Newman, Theorem 1.5](https://arxiv.org/pdf/1205.6612v4#page=3)

## Application to the physical theorems

In the [isotropic proof](../../lean/isotropic/IsingCommon/RealIsotropicClosed.lean#L10), `PublishedSiteExpansion` and `PublishedEnergyResponse` are conclusions. In the [anisotropic proof](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L16), `all_sources` provides the ordered plane expansion in each open phase, the boundary comparison, the box states, the homogeneous pair mixture and finite-graph GHS. The comparison, box-state and mixture theorems also cover critical couplings. The [critical magnetization estimate](../../lean/anisotropic/IsingCommon/StateCritical.lean#L53) supplies that case.

[Lean entry points](README.md) · [Type checks of the twelve statements](../verification/readback/PhysicalPorts.lean)
