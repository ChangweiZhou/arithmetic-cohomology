# Yuan–DGH 与一般 genus 3：可量化的正结果、明确的反例、剩余的真正缺口

**研究日期：2026-10-10。** 研究范围仅限 Yuan–DGH 内在二次高度形式能否替换 Ciani 三椭圆方向的统一定量优势。不额外假定新的厚度定理，不使用 ABC/Schinzel/Szpiro 等未经证明的推断。

**验证层级。** 本文对 Yuan 和 DGH 的原文定理、归一化与量词逐项核对；以下“新推导”是严格代数/线性代数论证，在其具名几何输入下成立，不是 Lean 认证。附带的脚本验证系数、零和极化恒等式和对角线退化；脚本不证明 adelic bigness 或 Betti-rank 定理。

## 0. 核心判决

- **可行**：一般 genus 3 上完整 Poincaré–Deligne 二次配对、translated Abel–Jacobi、高度下界以及固定 universal family 上的统一算术常数。无需椭圆商。
- **新且精确**：Gao 已证明一般 genus-3 Torelli locus 的 `D_4` 达到最大 generic Betti rank，且 `m=4` 维数上最优。Yuan 的译动映射 `τ(y,x)=y+4x−ω` 有纤维次数 **96**，Deligne 自配对为 **`128 Θ + 384 π_J^* N`**。这提供一个可写出所有系数的正交数证书，而非三个椭圆因子。
- **不成立**：DGH 的 generic full Betti rank 推出整个构型空间（甚至删除大对角线后的全 Zariski 开集）上统一正的 pointwise 最小特征值。Faltings–Zhang 差映射在大对角线上有核，逼近时最小特征值至多按距离的平方趋于 0。
- **尚未替换**：Ciani 的固定次数积分投影和 simultaneous stable-discriminant budget (`∑Δ_E≤2Δ_0`) 没有从 Yuan–DGH 的 rank/bigness 中自动出现。若要求与 Ciani 同强度的 local budget，需要另一个桥，而不是再求 Abel–Jacobi 恒等式。

## 1. 正确的原始定理和量词

**DGH [DGH21, Definition 1.5 / Theorem 1.6]**：对具有主极化和 level-ℓ (ℓ≥3) 的 abelian scheme `A→S`，一个不可约子簇 `Z⊂A` non-degenerate 意味着 **存在一点** Betti 微分达到最大实 rank `2 dim Z`，亦即 `max_x rank_R(db|_Z)_x=2dim Z`，*并非* 每一点满秩。在 `Z` non-degenerate 且支配 `S` 时，存在 `c1>0`, `c2≥0` 以及稠密 Zariski 开集 `U⊂Z`，满足 `ĥ_A(P)≥c1 h_S(π(P))−c2`。`c_i` 依赖所固定的 `A/S`, `Z`, 极化、level、height embedding；把它们取成 universal genus-3 数据以后可以对曲线统一，但不能视为数值显式或逐点谱间隙。DGH 在 §1.2 (1.3) 定义 `D_m(P0,…,Pm)=(P1−P0,…,Pm−P0)`，以 Gao 的非退化判据说明 **m 足够大** 后适用。Gao 的原文还提供了本项目特别关键的**更精确门槛**：Theorem 1.2′ 对 generically finite `S→M_g`（在有限基变更后有 section）证明 `m≥dim S+1` 已足够，因此 `dim S=6` 时 `m≥7`；而在代数 monodromy 单纯连通的**完整 Torelli locus**，Corollary A.4 + Remark A.5 已将 Faltings–Zhang 差映射改进到 **`m≥4`**。后者在一般 genus 3 是维数上最优的 generic-rank 门槛：来源 `dim S+(m+1)=7+m`，靶的总可变 Betti 维数是 `2gm=6m`，所以满秩需要 `2(7+m)≤6m`，即 `m≥4`。特别注意：Gao 的 `m=4` 是 generic Betti rank 的结论，不是 Ciani 整数格的四因子分解。

**Yuan [Yua, Theorems 2.10, 3.2, 4.1, 4.5]**：`Θ` 是 **两倍** principal theta 的对称刚性化类，`[2]^*\bar Θ=4\bar Θ`。`N=π_*〈\bar ω_a,\bar ω_a〉`。在 `π:X→S` maximal variation（即 `S→M_g` generically finite）时，`\bar N` nef 且 big，并且在 `J` 上的译动 self-Deligne pairing nef 且 big。Theorem 4.1 给出的是某个 fiber power 的 `big`，由此对于选定的辅助高度存在某个 `ε>0` 和删去有效截面的零集后成立的高度比较；**未声称 ε 是一个对所有局部 Betti 坐标一致的最小奇异值下界**。

参考原文：
- [DGH21](https://arxiv.org/pdf/2001.10276)，pp. 5–6（Definition 1.5, Theorem 1.6 和 `D_m`）；pp. 9–12（Betti form）。
- [Yua](https://arxiv.org/pdf/2108.05625)，Theorem 2.10 p.37；Theorem 4.1 p.60；Theorem 4.5 p.68；Theorem 3.2。
- [Gao](https://ziyangjeremygao.github.io/articles/BettiRank.pdf)，Theorem 1.2′ (p.4) 与 Corollary A.4 / Remark A.5 (p.32)：`m≥7` 的一般六维族，`m≥4` 的完整 Torelli locus。

## 2. 正定理 A：零和加权差映射具有完整而精确的配对

令 `P_0,…,P_m` 为同一条曲线上的点，整数 `n_0,…,n_m` 满足 `∑ n_i=0`。设

\[
 \Phi_{\boldsymbol n}(P_0,\dots,P_m)=\sum_{i=0}^m n_i[P_i]\in J(C).
\]

在对称刚性化的规范 theta-adelic 类上，**有等式**

\[
\boxed{\Phi_{\boldsymbol n}^*\bar\Theta
  =\sum_i n_i^2p_i^*\bar\omega_a
   -2\sum_{i<j}n_in_j\bar\Delta_{ij}.}\tag{A}
\]

**证明**。任取基点，将 `z_i=[P_i−P_0]` 视为带有二次高度的空间。对任意二次型 `q`，零和关系给出

\[
q\Big(\sum_i n_i z_i\Big)
=-\sum_{i<j}n_i n_jq(z_i-z_j).
\]

这来自对两端完全展开、使用 `∑n_i=0`；对规范 theta 线丛也可通过 cube/polarization 定理提升为 `\widehat{\mathrm{Pic}}_{\mathbb Q}` 中的相等。由 Yuan Theorem 2.10(2)：

\[j_{ij}^*\bar\Theta=2\bar\Delta_{ij}+p_i^*\bar\omega_a+p_j^*\bar\omega_a.\]

把它代入零和表达式。`p_i^*\bar ω` 的系数为 `-n_i∑_{j\ne i}n_j=n_i^2`，得证。注：这一公式**要求零和**；无此条件时还有基点/译动项，不可省略。

**意义**：对于一般 genus 3，旧 Ciani 路线的“高度与交叉项代数”已经全部被 (A) 取代。不需要三重椭圆直和，也不需要新的投影恒等式。

## 3. 正定理 B：Yuan 的 genus-3 内在正交数证书

设 `g=3`, `\kappa(x)=[4x-\omega]`，`\tau(y,x)=y+4x-\omega`，`
\bar L=\tau^*\bar\Theta` 为 `J×_S X→J` 上的线丛。Yuan Theorem 2.10(1)(3) **直接给出**

\[
\boxed{\kappa^*\bar\Theta=24\bar\omega_a-\pi^*\bar N},\qquad
\boxed{q_{1*}\langle\bar L,\bar L\rangle
       =128\bar\Theta+384\pi_J^*\bar N=: \bar M.}\tag{B}
\]

由 `deg ω=4`，因此 `deg(L|_{X_y})=24·4=96`。这个 96 是**真实的纤维次数**，不是 rank 或经验系数。

固定 maximal-variation genus-3 moduli chart `S`（带 level），则在几何 generic 情形 `dim S=6`, `dim J=9=:d`。由于 `\bar Θ` 在 Jacobian 纤维上 ample、`\bar N` 在 `S` 上 nef/big，Yuan 的交数论证推出 `\bar M^9>0`。作为检查，其展开包含严格正项

\[
\binom93 128^3 384^6\cdot48\cdot\bar N^6,
\quad 48=(\Theta^3)_{J_s}=3!\,2^3.\tag{C}
\]

对 `m≥d`，写 `\bar L_m=∑_{i=1}^m p_i^*\bar L`，Yuan Theorem 4.1 的投影公式及 nef 性给出重要的正项

\[
\boxed{\bar L_m^{d+m}\ \ge\ 
\frac{(d+m)!}{2^d}\,96^{m-d}\,\bar M^d>0,}\tag{D}
\]

这里的 `d=9` 指**以域为底的几何** `J` 的维数。**数域的直接算术版本不同：**若取通常的 `\mathbb Z[1/N]` 上 universal genus-three 模型，`dim S=7`, `d=dim J=10`（绝对维数）。因此 Yuan Theorem 4.1 的直接充分条件为 **`m≥10`**；`M^{10}` 的正项为 `\binom{10}{3}128^3 384^7\cdot48\cdot N^7`，而 `L_m` 的相应交数指数为 `10+m`。不应将域上的 `m≥9` 当作数域上算术高度不等式的直接门槛。(D) 是 Yuan 交数展开的正项，应用时仍须保留 projective model／adelic intersection 的前提。

**一种有条件的定量表达**。固定 nef 辅助高度类 `\bar H` 并设 `V=\bar L_m^{d+m}>0`, `I=\bar L_m^{d+m-1}\cdot\pi^*\bar H>0`。adelic Siu 不等式给出

\[
\widehat{\mathrm{vol}}(\bar L_m-\epsilon\pi^*\bar H)
\ge V-(d+m)\epsilon I>0
\]

只要

\[
\boxed{0<\epsilon<\frac{V}{(d+m)I}.}\tag{E}
\]

故存在稠密 Zariski 开集 `U`，对其代数点有相应的高度比较 `h_{\bar L_m}\ge\epsilon h_{\bar H}`（选定规范后允许一个固定有界加项）。**这就是无需椭圆分解的、交数层面可量化的高度分解**：其余困难被精确隔离在 `V`、`I` 的几何/adelic 值与删去的零集。不能把 (E) 当成完全有效的 genus-only 数值，因为尚未统一计算分母、排除集和近边界行为。

## 4. 反例定理：Betti 满秩绝不能推出全构型统一谱间隙

固定任意一条光滑 genus-3 曲线 `C/\mathbb C` 和 `m≥2`。定义

\[D_m:C^{m+1}\to J(C)^m,\quad(P_0,\dots,P_m)\mapsto(P_1-P_0,\dots,P_m-P_0).\]

取大对角线点 `x=(P,\dots,P)`，选定非零 `v\in T_PC`。利用 Abel–Jacobi 切微分 `A_P:T_PC\to T_0J`，有

\[
(dD_m)_x(v_0,\dots,v_m)
=\big(A_P(v_1-v_0),\dots,A_P(v_m-v_0)\big).
\]

于是

\[\boxed{(dD_m)_x(v,\dots,v)=0.}\tag{F}
\]

大对角线不在 Betti 全秩集里。更强地，设构型参数 `P_i=P+t_i` 在一个复坐标圆盘里变化，取同一来源的单位切向量，则 `A_{P_i}=A_P+O(t_i)`。将 `(v,\dots,v)` 代入 `dD_m`，可得

\[
\|dD_m(v,\dots,v)\|^2\le C\max_i|t_i|^2,
\]

从而在局部固定的平滑 Hermitian 度量与 Betti form 下

\[
\boxed{\lambda_{\min}(G_{\mathrm{Betti}}(x))
\le C'\max_i|t_i|^2\longrightarrow0.}\tag{G}
\]

任何稠密 Zariski 开集都可以沿复解析路径趋近这一大对角线，因此即使开集每一点都满 rank，`\inf_U\lambda_{\min}=0`。这与 DGH 的 `max rank=2dim` **没有矛盾**。DGH 的全局算术高度比较仍可在删去的子簇以外成立；它不是处处成立的分析 coercivity。

此障碍发生在**一条固定的光滑曲线**上，完全不涉及坏约化、厚度或 Jacobian 分裂。因而任何“对整个 `D_m` 空间取正谱隙，再恢复 Ciani factor 2”的方案在逻辑上已被否决。

## 5. 替代命题：紧集上局部正谱隙，加上全局交数正性

令 `U_{\rm rk}` 为 `D_m` 的 Betti 微分满 rank 的复解析开集。在局部选定任何平滑正的域/靶度量，令 `G_x=(db_x)^*H_x(db_x)`。对任意 `K\Subset U_{\rm rk}`（`K` 紧），连续性与紧性给出

\[
\boxed{\lambda_{\min}(G_x)\ge\varepsilon_K>0\quad(x\in K).}\tag{H}
\]

这是正确的**局部定量**非退化。它不能推广到整个 Zariski 开集；`\varepsilon_K` 在靠近大对角线时必然趋于零。比较而言 (D)–(E) 是**全局算术**正性；两者应分层保存，而不是混成一个假设。

## 6. 与 Ciani 机制的严格比较

| 结构 | Yuan–DGH 一般 genus 3 | Ciani 三椭圆商 |
|---|---|---|
| 典范高度与基点相容 | 完整成立，(A) | 三个独立分量可重组 |
| 正性 | nef/big 与 generic Betti full rank | 各因子极化正，固定次数同源 |
| quantitative bound | 交数比 `V/I`；局部仅 `ε_K` | 有具体整系数投影与 elliptic quotient discriminants |
| 逐素点 simultaneous coefficient `2` | **不能**由 rank/bigness 推出 | 利用 involution characters、edge flows 证明 |
| uniform local spectral gap | 大对角线反例否定 | 同样不能泛化到所有差点构型 |
| 遗留核心 | 交数常数/例外集及其对目标的有效性 | 拥有特定 quotient 所给的局部额外信息 |

**关键防错：** 不可由 (A) 的交叉项“可写出”推断可按固定有界整数基正交化；一般 Jacobian 往往绝对单，Gram–Schmidt 的实基会依赖曲线与点、不能代替有界同源次数，更不会自动控制稳定判别式。DGH 的高度不等式具有 genus-uniform 的算术应用，故也不能因为 (G) 就声称它“不能定量”。它只是**没有所需的同一种定量性**。

## 7. 下一步（只做一件数学上的事）

选择 universal genus-three level chart，并固定 Yuan `\bar H=\bar\Theta+\pi_J^*\bar\lambda+\bar O(c)`。若求对数域有意义的算术高度下界，先把 `d` 固定为 **10** 并使用 `m≥10`；域上的几何测试可取 `d=9`。计算或估计 **同一交数比**

\[ \rho_3(m)=\frac{\bar L_m^{d+m}}{(d+m)\bar L_m^{d+m-1}\cdot\pi^*\bar H}.\]

这是真正能够把 Yuan 大性提升为可交付数值参数的目标（须说明 compactification、adelic normalization、例外集）；不预先引入厚度估计，也不要求存在三椭圆分解。若目标进一步变成 Ciani 式逐素点上界，应另写比较定理，明确需要增加的几何输入，**不能**将 Betti rank 称为该上界的证明。

## 8. 复核与形式化边界

1. `verify_yuan_dgh_genus3.py`：27 项精确/线性代数检查通过；包括 96、128、384、零和极化、`D_2` 退化及 `O(t^2)`。
2. 检查**不**验证 DGH 的 Ax–Schanuel 非退化判据、Yuan 的 adelic Siu/交数存在性，也不证明任一 genus-3 特定族的 Betti 非退化假设。
3. 不是新的 Lean 完成；工作被刻意限制为可审计的数学命题。
4. 若进入 Lean：先 formalize zero-sum quadratic identity 和 (F) 的 finite-dimensional differential linear algebra；Néron/Deligne 几何接口继续作为**显式的**尚未形式化的真实依赖，不能将 (D) 或 local coefficient 2 直接作为假设伪装成结论。


## Lean checkpoint (2026-10-10)

`RequestProject.Parshin.YuanDGHQuantitative` adds kernel proofs of the necessary genus-three dimension count (m >= 4), distinct numerical thresholds 7/9/10, degree 96, fibre theta intersection 48, positive mixed coefficients in dimensions 9 and 10, a conditional fibre-power intersection consumer, the strict Siu ratio inequality and an explicit positive half-ratio choice. The projection-formula and adelic-volume lower bounds are explicit inputs, not proved geometric theorems.

`Diagonal.lean` constructs the difference-differential linear algebra, proves its nonzero constant-vector kernel, and proves injectivity of the attached script's D2 tangent model for every nonzero real parameter. Its diagonal-vector energy is exactly 2t² and has no uniform positive lower bound on the punctured parameter line. This is a real linear-algebra counterexample; it does not construct a curve's Betti differential, its metric, or a minimum eigenvalue. The analytic path/density and O(distance²) claims for actual curves remain unformalized.

`compact_positive_bound` proves the extreme-value-theorem step for any continuous positive real function on a nonempty compact set. Instantiating it with the Betti minimum eigenvalue requires the actual metric, eigenvalue continuity and positivity.

The prior `AbelJacobiYuanDGH` package supplies conditional weighted theta formulas and genus-three canonical/translation coefficients 24, 128 and 384. Its rational line-class pairing inputs remain explicit; these are not constructions of metrized Poincare or Deligne line bundles. No Gao/DGH rank theorem, adelic Siu theorem, universal moduli chart, effective genus-only height constant, local discriminant coefficient 2, or thickness inequality is established by this package.

The exhaustive audit checks every declaration in both new proof modules, recursively rejecting all axioms except propext, Classical.choice and Quot.sound. Focused build results are recorded in the integration receipt. No full repository build is claimed.
