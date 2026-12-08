# Ising 系列稿件的定理与证明机制对照

本稿的 Theorem 1 和 Theorem 2 分别对应 34 页重构稿的 Theorem 8.1 和 Theorem 1.2(i)。下面的对照依据各版本的定理陈述与相应证明段落。系列稿件中的较强或不同范围的主张按其原文列出，本文的证明依赖见另附数学核验报告。

| 对照对象与定位 | 对象、导数、系数域 | 承重证明机制 | 与独立稿的精确关系 |
| --- | --- | --- | --- |
| 34 页 *Natural Boundaries and Differential Transcendence of the Full Susceptibility of the Square-Lattice Ising Model*，Theorem 8.1、Theorem 1.2(i)、§8.1–§8.3 | 一般 $\mathbb C(x)[[r]]$ 系列，以及高温和低温连通磁化率分别在 $\mathbb C(K_h,K_v)$ 上的全部混合导数 | 最低赋值线性化，首个允许粒子数的系数极点，有限阶导数域计数 | 两个主定理与主要机制均已在此稿。独立稿补出物理分支渐近、可核查的局部收敛界和从任意正实物理胚的传播。第 8 节见 PDF 第 31–33 页。[固定版本源码](https://raw.githubusercontent.com/LeoLam233/square-lattice-ising-susceptibility/143b0110f01b318771e07797ef8e38a6a686f833/alternative-proof/ising-susceptibility-reconstructed.tex) |
| 同一 34 页稿的 Theorem 1.1 与 Theorem 1.2(ii) | 双复耦合物理域的自然边界，以及每个固定正物理耦合比和各向同性变量中的单变量结论 | 原稿 §§2–7 的全局粒子尾、共振、边界正则性与特殊切片分析 | 这些是与本文双变量代数结论分开的定理。本文在小 $r$ 的局部正规和上使用有理 Taylor 系数。[固定版本源码](https://raw.githubusercontent.com/LeoLam233/square-lattice-ising-susceptibility/143b0110f01b318771e07797ef8e38a6a686f833/alternative-proof/ising-susceptibility-reconstructed.tex) |
| *The Full Jet Relation Ideal of Ising Fourier Responses*，Full-Jet MADI，§1 主定理及结尾的范围讨论 | 各相分别处理，含耦合与动量四指标混合导数、任意有限多个实动量类。系数是全局亚纯耦合函数。扣除反射等式与端点奇阶零值后讨论剩余导数 | 从假设的关系恢复固定粒子数的局部密度，再用三次周期、两簇鞍点和余法向的 Zariski 稠密性排除共同微分约束 | 按其定理陈述，在零动量取两个动量微分阶为零并缩小基域，即包含本文的 Ising 结论。本文给出这个子结论的一条独立证明，并证明对任意有理系数形式级数的通用判据。核对版本为本地 `supplements/ising-madi-full-jet-closure/ISING_MADI_FULL_JET_CLOSURE.tex`。 |
| UISDC R002，*Natural boundaries and differential transcendence of the full Ising susceptibility*，统一定理的最后一项。另核对 11 月 21 日稿 *Boundary jets of the full square-lattice Ising susceptibility* | 每个固定有限正物理比 $J_v/J_h$ 的温度直线，在一变量温度有理域上排除代数 ODE。各向同性亦取 $s=\sinh(2K)$ | 全粒子尾的边界导数预算，首个共振或负边导数增长，以及解析 ODE 的分离子与局部延拓 | 这些按指定曲线的定理与本文的双变量全混合结论互有区别。任意横向导数无法由指定曲线的切向导数恢复，限制到曲线也可失去代数独立性。版本来源为本地 `supplements/uisdc-r002/UISDC_R002_20261113_EDITED.tex` 及 `UISDC-2026-11-21b.tex`。 |
| *Boundary jets of the anisotropic square-lattice Ising susceptibility*，统一定理 (viii) 及 Corollary 11.1 “The radial derivation” | 统一定理包含各向同性与每个正物理比的单变量结论。径向推论在 $\mathbb C(K_h,K_v)$ 上处理 $V=K_h\partial_{K_h}+K_v\partial_{K_v}$ 的迭代 | 分离子边界判据和相内解析性。径向推论沿固定比直线把 $V$ 化为温度参数乘沿线导数，清除系数中公有的直线因子 | $V$ 的迭代是一个导子的塔。本文允许两个独立偏导的任意混合。每个 $V^nX$ 的最高阶部分含非零的 $K_h^n\partial_{K_h}^n X$，故作为物理平面上的子族，径向独立性由本文的混合结论涵盖。这个蕴含在双变量域内成立。[系列仓库与版本表](https://github.com/LeoLam233/square-lattice-ising-susceptibility) |
| *Natural boundary and differential transcendence of the isotropic square-lattice Ising susceptibility*，主定理 | 两个各向同性温度胚，分别在 $\mathbb C(s)$ 上的微分超越性。稿件也处理其物理温度因子与相应级数变量 | 全粒子尾的径向边界估计、首个共振和解析 ODE 判据 | 是各向同性单变量命题。本文保留两个独立变量，未用该结论来排除混合 PDE。[系列仓库与版本表](https://github.com/LeoLam233/square-lattice-ising-susceptibility) |
| 原八篇自然边界系列，低温、高温、固定比、独立复耦合各有两个版本 | 两相的完整物理磁化率，在各自给定域或固定比温度直线上的自然边界问题 | 实或复动量积分、端点与谱域几何、共振项和全粒子尾的解析延拓估计 | 与本文共用经典物理对象和粒子表示。本文的非抵消发生在一个有限的 Taylor 系数中，完整解析函数的边界非抵消由这些稿件另行研究。[八篇总览](https://github.com/LeoLam233/ising-bulk-natural-boundary) |

## 成果归属

- **已有定理的独立证明。** 对照 34 页稿，两个主定理都已有陈述和同源的基本证明。因此本稿是独立重构与补写。对照更广的 Full-Jet MADI，本稿的二维 Ising 应用落在其已陈述的零动量子情形，但两篇所用的核心步骤不同。
- **可单独使用的一般工具。** Theorem 1 只需有理系数与无限多个极点聚点，允许任意有限混合微分阶和次数。在已核对的公开文献中，经典判据是线性版本，近年的三维压力预印本包含近乎相同的最低阶线性化和第一极点冲突。一般定理的自包含表述有用途，机制的归属须与这些平行来源一起说明。[经典线性判据](https://doi.org/10.1016/S0012-365X(02)00352-7) · [三维非线性论证](https://arxiv.org/abs/2612.02396v1)
- **本次重构新增的证明细节。** 直接的局部双粒子因子不等式、两个物理图的量化渐近，以及通过连通实相转移到任意物理胚，使依赖链可以逐项核查。它们支撑既有主定理。本文未扩大主定理到两相联合、含动量的关系理想，或任意固定比的单变量方程。
