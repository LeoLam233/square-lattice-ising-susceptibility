# 二维 Ising 磁化率的文献与原创性核验记录

核验日期为 2026 年 12 月 8 日。结论是，粒子积分、Vandermonde 常数项与各向异性系数的单位根极点均有明确的经典背景。相对于线性系数极点定理，本文给出适用于任意有限混合代数 PDE 的一般定理，并把它用于完整二维 Ising 高低温两相。另一方面，近期三维 Ising 压力研究已使用高度相近的最低阶线性化。以本文的具体陈述、证明适用条件和两相应用来定位贡献较为准确，优先权未定。

## 经典文献和承重输入

| 文献 | 已核对的材料 | 对本文的作用 |
| --- | --- | --- |
| Wu、McCoy、Tracy、Barouch，Phys. Rev. B **13** (1976), 316–374 | 核对出版页。原稿所用的精确全格点粒子公式则核对后来的 ONGP 形式 | 交代奇偶粒子展开的经典来源。[出版页](https://doi.org/10.1103/PhysRevB.13.316) |
| Orrick、Nickel、Guttmann、Perk，J. Stat. Phys. **102** (2001), 795–841 | (1.8)–(1.10) 给约化磁化率与两相外因子，(2.9) 给 $\cot^2\alpha$，(3.13)–(3.16) 和 (3.19)–(3.20) 给约束粒子积分、色散量及配对因子，(4.1)–(4.2) 核对零粒子项和连通减法。§3.2 Theorem 1 为线性系数极点定理，§3.3 讨论固定粒子积分的 D-finiteness | 这是本文唯一承重的模型专门结果。本文的 $r,x$ 展开和非抵消另行证明。[公开全文](https://arxiv.org/pdf/cond-mat/0103074) |
| Hansel、Maillard、Oitmaa、Velgakis，J. Stat. Phys. **48** (1987), 69–80。Guttmann 与 Enting，Phys. Rev. Lett. **76** (1996), 344–347 | 前者全文处理各向异性部分重求和，含平方格与简单立方格的有限项资料。后者出版页将二维磁化率归类为基于系列的有力证据。有限阶资料和判据的用法也由后续 Guttmann §3、ONGP §3.2 交叉佐证 | 单位根系数极点和以各向异性展开测试可解性的历史来源。1996 年论文仅直接核对到出版页及摘要。[1987 全文](https://www.lptmc.jussieu.fr/files/maillard/PUB2/IsingCubic1987.pdf) · [1996 出版页](https://doi.org/10.1103/PhysRevLett.76.344) |
| Guttmann，*Indicators of solvability for lattice models*，Discrete Math. **217** (2000), 167–189，§3 | 核对在一个 $\tanh K$ 固定时对另一变量作部分重求和的高温系列。原文观察到三、五次单位根的极点分别从 $H_4,H_{12}$ 出现，并将其与 $3,5$ 粒子项的首阶联系起来。向所有奇粒子数推广在该处以系列证据和预测呈现 | 因此高温端的首次粒子出现机制已有明确先例。本文以固定谱变量的展开给出对任意奇素数的证明，并证明低温分支。[作者公开全文](https://bpb-ap-se2.wpmucdn.com/blogs.unimelb.edu.au/dist/0/310/files/2019/09/viennafinal.pdf) · [出版 DOI](https://doi.org/10.1016/S0012-365X(99)00262-9) |
| Bousquet-Mélou 与 Rechnitzer，*Lattice animals and heaps of dimers*，Discrete Math. **258** (2002), 235–274，Lemma 9。Rechnitzer，*Haruspicy 3*，J. Combin. Theory Ser. A **113** (2006), 1031–1049 | Lemma 9 从 $r$ 方向线性 ODE 得到标量线性递推，分母由随序号变化的首系数控制。首系数按序号最高幂缩放后，极点的有限聚点落在固定最高次系数的零点。Rechnitzer 后续工作在格动物上使用该判据 | 为本文最高阶系数的聚点控制提供精确先例。本文先通过非线性关系的最低阶线性化得到对新系数的线性 $x$-微分算子，再比较极点阶。[Lemma 9 全文](https://studylib.net/doc/11127400/lattice-animals-and-heaps-ofdimers-mireille-bousquet-m%25el...) · [出版 DOI](https://doi.org/10.1016/S0012-365X(02)00352-7) · [Rechnitzer 预印本](https://arxiv.org/abs/math/0408054) |
| Guttmann、Jensen、Maillard、Pantone，J. Phys. A **49** (2016), 504002 | 全文及摘要核对了各向同性一变量问题，长级数搜索排除受给定规模约束的一些候选代数 ODE | 说明微分代数问题的早期文献位置。本文的完整证明采用两个独立耦合。[全文](https://arxiv.org/pdf/1607.04168) |

34 页原稿的其他经典引文亦作了范围核对。Nickel 1999、2000 两文的题名、卷页和主题通过 ONGP §3.2、后续文献和书目记录交叉核对，出版站全文本轮未能直接读取。Nickel 奇点属于固定粒子积分的解析问题，本文所需的极点属于弱耦合比 Taylor 系数。Tracy–Widom 2013 的自然边界结果针对低温对角磁化率，2014 文研究低温各向同性粒子项在单位圆上的奇点。Boukraa、Hassani、Maillard 讨论各向异性有限重积分的奇点与 holonomy。Bugrij–Lisovyy 的有限圆柱磁化率、Iorgov–Lisovyy 的周期格点 form factor 与椭圆行列式提供历史背景。本文正文的局部收敛证明不调用这些奇点、圆柱或行列式结论。[Nickel 的记载见 ONGP §3.2](https://arxiv.org/pdf/cond-mat/0103074#page=14) · [Tracy–Widom 2013](https://arxiv.org/abs/1307.5913) · [Tracy–Widom 2014](https://arxiv.org/abs/1403.3966) · [Boukraa–Hassani–Maillard](https://arxiv.org/abs/1207.1784) · [Bugrij–Lisovyy](https://arxiv.org/abs/hep-th/0106270) · [Iorgov–Lisovyy](https://arxiv.org/abs/1012.2856)

## 非线性形式判据和近期平行工作

| 文献 | 已读取的关键位置 | 与本文的重合和区别 |
| --- | --- | --- |
| Jinzheng Li、Yuqi Li、Yidi Qi、Hao-Yu Sun，arXiv:2612.02396v1 | §2.4，式 (2.7) 和 Lemma 2.3。§3.6 区分二维压力的首阶极点与三维低温压力的多项式次数机制 | 最近且最接近。该文对等横向耦合的简单立方格高温压力，采用最小总次数关系、Euler 导数、首次非零线性化、最高纵向导数极点阶，以及固定次数的分子多项式与同阶出现的本原根数冲突。其有限 jet 的线性增长引理也与本文的扩域工具平行。本文把递推用于一般有理系数，用首系数在序号趋于无穷时的局部一致极限控制整个极点集合的聚点。二维磁化率的粒子公式、任意奇素数的两相非抵消、物理反演分别证明。[版本页](https://arxiv.org/abs/2612.02396v1) · [§2.4 与 Lemma 2.3](https://arxiv.org/pdf/2612.02396#page=8) |
| Z. C. Tu，arXiv:2611.37518v1 | 原文摘要及 §6，尤其 Lemmas 6.1–6.3 | 对三维高温压力证明首次 cyclotomic 极点与非 D-finiteness。局部极点阶与首项系数是相近思想，§6 给出线性微分障碍，并另有泛型特化论证。[预印本](https://arxiv.org/pdf/2611.37518) |
| Ran Luo、Jiahua Tian，arXiv:2610.20569、2611.08033 | 原文摘要与后者的极端液滴及 Galois 或非阿基米德估值段落 | 涉及非零场 Ising 的低温自由能与相关量，使用液滴增长机制；模型、观测量及微分障碍均需单独区分。[十月预印本](https://arxiv.org/abs/2610.20569) · [十一月预印本](https://arxiv.org/abs/2611.08033) |
| Sibuya–Sperber (1981)；Laohakosol–Kongsakorn–Ubolsri (1990)；Krattenthaler–Rivoal，arXiv:2502.09259；Kolchin 的微分维数多项式 | 首项核对出版信息，并以 Krattenthaler–Rivoal 引言核对其有限赋值增长结论。后两篇读取公开全文中的引言和定理。微分维数计数核对公开综述和相关论文 | 算术文献研究一变量代数 ODE 约束下数值 Taylor 系数的分母、大小或 $p$-进增长，和本文关于 $\mathbb C(x)$ 上混合 PDE 的复平面极点聚点相邻。有限阶 jet 的二次与一次增长比较属于经典微分维数方法，本文给出所用特例的直接证明。[Sibuya–Sperber](https://annals.math.princeton.edu/1981/113-01/p05) · [Hurwitz 型算术分母](https://doi.org/10.1017/S1446788700029955) · [Krattenthaler–Rivoal 全文](https://arxiv.org/pdf/2502.09259) · [微分维数背景](https://arxiv.org/abs/1703.00509) |

## 源稿版本与可主张的贡献

- 工作区定位到同题的 `alternative-proof/ising-susceptibility-reconstructed.tex` 和 `.pdf`。实际文件名采用连字符。三份本地检出的副本逐文件 SHA-256 一致，PDF 为 34 页。TeX 的 SHA-256 是 `6813cbcff33e96d0bda1b461b56894916d1b2e4b4d1054e69f713edacd84343e`，PDF 的 SHA-256 是 `ba1d3f09e71a264e6068576cbb9532a8a553963b6c4ce4986a225c6f3a9ee9fe`。[定位到的仓库](https://github.com/LeoLam233/square-lattice-ising-susceptibility) · [固定版本源文件](https://raw.githubusercontent.com/LeoLam233/square-lattice-ising-susceptibility/143b0110f01b318771e07797ef8e38a6a686f833/alternative-proof/ising-susceptibility-reconstructed.tex)
- 带有第 8 节的 Git 提交 `143b0110f01b318771e07797ef8e38a6a686f833` 的提交者时间为香港时间 2026 年 12 月 1 日 21:40:21。Li 等 arXiv v1 提交时间换算为香港时间 2026 年 12 月 2 日 02:41:40。Git 提交记录与 arXiv 提交记录分别指向可识别版本，首次公开时间和作者之间的方法传播关系仍未核定。不能据此建立优先顺序。[固定版本源文件](https://raw.githubusercontent.com/LeoLam233/square-lattice-ising-susceptibility/143b0110f01b318771e07797ef8e38a6a686f833/alternative-proof/ising-susceptibility-reconstructed.tex) · [arXiv 版本历史](https://arxiv.org/abs/2612.02396v1)
- 相对于 34 页稿，本次交付的两条主定理为已有成果的独立论文重构。相对于已查的传统线性判据，数学增量是最低非零线性化导出的混合代数 PDE 障碍，以及用最高 $x$ 导数的系数控制任意极点聚点集合。两相应用的模型专门部分是任意奇素数对应的精确首项和其在有限 Taylor 系数内的严格非抵消。全文保留经典积分、单位根现象和 Vandermonde 恒等式的归属。
- 本轮检索使用了 arXiv、出版页、作者公开全文和可定位的版本化源码，覆盖完整磁化率各向异性重求和、形式代数方程的系数分母和近期三维 Ising 非线性障碍。核验范围为与本稿证明相关的段落。可读取资料中尚未定位到一份更早同时以相同普适性陈述有限聚点定理并证明二维完整两相混合结论的公开来源。1996 年 PRL、Nickel 两篇和 Sibuya–Sperber 的原始全文访问边界，连同未公开或未索引稿件的时间线，仍是优先权核验的限制。
