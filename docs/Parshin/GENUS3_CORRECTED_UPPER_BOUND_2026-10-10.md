# 一般 genus 3 的 Arakelov 上界：Zhang 修正后的有限成本与真正剩余项

**2026-10-10；数学推导备忘录。** 本文只研究真正的 Arakelov 自交数 \(W=\bar\omega_{\mathrm{Ar}}^2\) 的**上界**，不以 admissible self-intersection 或 DGH 的点高度下界替换目标。本文没有宣称证明一般 genus-three arithmetic BMY，也没有新的 Lean 验证。\(K\) 是数域，\(C/K\) 是光滑、几何连通 genus-three 曲线；允许有限扩张取得半稳定约化，以下交数均除以 \([K:\mathbb Q]\)。

## 1. 正确的精确恒等式

定义：

\[
\begin{split}
W(C)&=\frac1{[K:\mathbb Q]}\langle\bar\omega_{\mathrm{Ar}},\bar\omega_{\mathrm{Ar}}\rangle,\\
A(C)&=\frac1{[K:\mathbb Q]}\langle\bar\omega_a,\bar\omega_a\rangle,\\
G(C)&=\frac1{[K:\mathbb Q]}\langle\Delta_{\mathrm{GS}},\Delta_{\mathrm{GS}}\rangle,\\
\Phi_{\mathrm{fin}}&=\frac1{[K:\mathbb Q]}\sum_{v\nmid\infty}\varphi(\bar\Gamma_v)\log Nv,\\
\Phi_\infty&=\frac1{[K:\mathbb Q]}\sum_{\sigma:K\hookrightarrow\mathbb C}\varphi(C_\sigma),\\
E_{\mathrm{fin}}&=\frac1{[K:\mathbb Q]}\sum_{v\nmid\infty}\epsilon(\bar\Gamma_v)\log Nv.
\end{split}
\]

Zhang [引自 de Jong, Theorem 4.1] 和 admissible/Arakelov 比较 [de Jong, (4.4)] 给出 **两个不同的等式**：

\[
G=\frac74A-(\Phi_{\mathrm{fin}}+\Phi_\infty),\qquad W=A+E_{\mathrm{fin}}.
\]

消去 \(A\)，获得正确的目标同一性：

\[
\boxed{W=\frac47(G+\Phi_\infty)+B_{\mathrm{fin}}},\qquad
B_{\mathrm{fin}}=\frac1{[K:\mathbb Q]}\sum_{v\nmid\infty}\bigl(\epsilon_v+\tfrac47\varphi_v\bigr)\log Nv.
\tag{I}
\]

\(B_{\mathrm{fin}}\) **不是** tropical period Gram trace。任何将其删掉的上界推理均无效。注意 \(G\) 的非负性在一般数域情况下并非可任意调用的定理；此处不假设符号。

## 2. 有限处的通用上界定理

对于一个 genus-three polarized metrized graph \((\Gamma,q)\)，令 \(\delta_0\) 为所有非桥边长度之和，\(\delta_1\) 为桥边长度之和。记规范除子各顶点系数为
\(k_v=\operatorname{val}(v)-2+2q(v)\ge0\)，且 \(\sum_v k_v=4\)。

**定理（通用有限处联合账本）**：

\[
\boxed{0\le\epsilon(\Gamma)+\frac47\varphi(\Gamma)
\le\frac{13}{14}\delta_0(\Gamma)+\frac{17}{7}\delta_1(\Gamma).}
\tag{II}
\]

**证明。** de Jong (2.3) 在 \(g=3\) 给出
\(
\lambda=\varphi/21+(\delta+\epsilon)/12
\)。Cinkir 的恒等式 [de Jong, Proposition 5.1] 为
\[
28\lambda=12\tau+\frac12\theta+2L,\qquad
\theta=\sum_{v,w}k_vk_w r(v,w),\quad L=\delta(\Gamma).
\]
故
\[
B(\Gamma):=\epsilon+\frac47\varphi=12\lambda-L
=\frac{36}{7}\tau+\frac3{14}\theta-\frac17L. \tag{III}
\]

先考虑无桥图。由 Cinkir《The tau constant of a metrized graph and its behavior under graph operations》Corollary 5.8，**无桥度量图有** \(\tau\le L/12\)。该估计严格强于直接由有效电阻的 1-Lipschitz 性得到的 \(\tau\le L/4\)。对两个不同顶点，Menger 的边不交路径定理给出两条边不交的路径，长度 \(a,b\)，满足 \(a+b\le L\)。由 Rayleigh 单调性与并联电阻公式，
\[
r(v,w)\le\frac{ab}{a+b}\le\frac L4.
\]
因此
\[
\theta\le\frac L4\Bigl[(\sum_v k_v)^2-\sum_v k_v^2\Bigr]
\le\frac L4(16-4)=3L,
\]
其中最后一步使用 \(k_v\in\mathbb Z_{\ge0}\) 及 \(\sum k_v=4\)，从而 \(\sum k_v^2\ge4\)。代入 (III)：
\[
B(\Gamma)\le\left(\frac37+\frac9{14}-\frac17\right)L=\frac{13}{14}L.
\]

若有桥，将图分解为桥边及其无桥块。Zhang 的 \(\lambda,\epsilon,\varphi\) 对相应楔和分解可加 [de Jong, §2]。每条桥切分的两端 arithmetic genera 只能是 \(1,2\)，其归约为两顶点 genus \(1,2\) 的长度 \(\ell\) 线段。由 de Jong Example 5.3，\(28\lambda=8\ell\)，所以
\[
B_{\rm bridge}=12\lambda-\ell=\frac{17}{7}\ell.
\]
累加即得上界；下界由 \(\epsilon\ge0,\varphi\ge0\) 得到。\(\square\)

该证明对余特征 \(2\) 同样适用：只在取得半稳定模型后计算具有正长度的度量图，未使用奇特征假设。常数 \(13/14\) 并不声称最优；定理从已知图不变量公式导出。

## 3. 精确的一节点与双节点回归

下表中 \(\ell\) 表示长度，\(r=ab/(a+b)\)，\(L=a+b\)：

| 稳定图 | \(\lambda\) | \(\epsilon\) | \(\varphi\) | \(B=\epsilon+4\varphi/7\) |
|---|---|---|---|---|
| genus-2 顶点加一条非分离环 | \(3\ell/28\) | \(2\ell/9\) | \(\ell/9\) | \(2\ell/7\) |
| genus-1/genus-2 两顶点间一条分离边 | \(2\ell/7\) | \(5\ell/3\) | \(4\ell/3\) | \(17\ell/7\) |
| 两个 genus-1 顶点之间两条平行边 | \((3L+4r)/28\) | \(2L/9+4r/3\) | \(L/9+2r/3\) | \(2L/7+12r/7\) |

分离节点 \(\delta_0=0\) 但 \(B=17\ell/7\)：这独立检验了先前只用 toric cycle traces 控制 Arakelov 自交的错误。

## 4. 真正的上界归约（一般 genus 3）

记 \(D_i=[K:\mathbb Q]^{-1}\sum_{v\nmid\infty}\delta_i(\Gamma_v)\log Nv\)。结合 (I) 与 (II)，得

\[
\boxed{W(C)\le\frac47\bigl(G(C)+\Phi_\infty(C)\bigr)
+\frac{13}{14}D_0(C)+\frac{17}{7}D_1(C).}\tag{IV}
\]

对于任意给定 \(\alpha,\beta\)，欲证明原始形式的 \(W\le\alpha D_0+\beta D_1+C\)，其**精确的充要条件**为

\[
\boxed{\frac47(G+\Phi_\infty)\le
\alpha D_0+\beta D_1-B_{\mathrm{fin}}+C.}\tag{V}
\]

(IV) 给出下列**充分但非必要**条件：

\[
G+\Phi_\infty\le\frac74\left[
\left(\alpha-\frac{13}{14}\right)D_0+
\left(\beta-\frac{17}{7}\right)D_1+C\right].\tag{VI}
\]

尤其是对于 Ciani 形式的更强目标 \(W\le D_0-D_1+C\)，上述统一有限账本给出一个清楚的**充分条件**：

\[
\boxed{G(C)+\Phi_\infty(C)\le\frac18 D_0(C)-6D_1(C)+C.}\tag{VII-a}
\]

这仍未由 Yuan--DGH 推出；它指出一般推广所需的**非分离节约**（正的 \(D_0/8\)）和**分离全局补偿**（\(-6D_1\)）的确切方向。

特别是保留研究计划中系数 \(3\) 的上界 \(W\le3(D_0+D_1)+C'\) 时，充分条件简化为

\[
\boxed{G(C)+\Phi_\infty(C)\le\frac{29}{8}D_0(C)+D_1(C)+C.}\tag{VII-b}
\]

该条件尚**未证得**；它不是 Yuan–DGH 高度下界的推论。Wilms 的 \(\delta_F\) 下界允许将 \(W\le3(D_0+D_1)+C'\) 进一步用于旧账本含 \(\delta_F\) 的版本（仅差一个 genus-dependent 常数）。

## 5. 与 Ciani 上界机制的交汇位置

Ciani 的固定度数同源 \(J(C)\sim E_0\times E_1\times E_2\) 给予\(h_F(J(C))\) 的上界（有界同源成本）；椭圆的稳定判别式和同时骨架估计给出对 \(\sum h_F(E_i)\) 的有限处补偿。对一般 Jacobian，Yuan 的差映射／theta 配对可以写出同样的 admissible **恒等式**，但既不产生有限度数到椭圆乘积的映射，也不产生上述 \(G+\Phi_\infty\) 的上界。

我们现在可以**精确指明缺失的数学内容**：一个能在一般 genus-three 稳定图上进行有符号全局补偿的 Gross–Schoen/Ceresa 型高度**上界**，充分强到 (V) 或至少 (VII)。不能以 Betti rank 的 generic 满秩、Hadamard 形式的恒等式或 epsilon-free toric trace 取代这个上界。

与已知的模形式通路交叉核对：对一般非超椭圆 genus-three 曲线，de Jong Proposition 9.3/9.6 给出 \(\mathrm{ord}_v\chi'_{18}=2\mathrm{Ind}_v+2\delta_v\)，\(\mathrm{Ind}_v=H_v+2\delta_{1,v}\)。配合 Noether，恰有
\[
W=\frac43H+\frac13D_0+3D_1-
\frac23\sum_{\sigma}\log\|\chi'_{18}\|_{\sigma}
-\sum_\sigma\bigl(\delta_F(C_\sigma)-12\log(2\pi)\bigr),
\]
均按 \([K:\mathbb Q]\) 归一化。这是对同一缺口的**另一种精确表达**，不是额外的已证上界。

## 6. Source and verification status

- R. de Jong, *On the height of Gross–Schoen cycles in genus three*, **Research in Number Theory** 4 (2018), §2, Theorem 4.1, (4.4), Corollary 4.2, Proposition 5.1, §9, https://link.springer.com/article/10.1007/s40993-018-0131-0 .
- Z. Cinkir, *Admissible invariants of genus 3 curves*, **Manuscripta Mathematica** 148 (2015), 317–339, https://arxiv.org/abs/1405.7413 .
- Z. Cinkir, *The tau constant of a metrized graph and its behavior under graph operations*, Electron. J. Combin. 18 (2011), #P81, Corollary 5.8 (no-bridge tau bound), https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p81/pdf/ .
- S. Zhang, *Admissible pairing on a curve*, Invent. Math. 112 (1993); *Gross–Schoen cycles and dualising sheaves*, Invent. Math. 179 (2010).

状态：所列恒等式与有限图不等式是以已发表定理为基础的纸面推导；下界不是新发明；未完成一般 Arakelov/BMY 上界、未完成新 Lean 验证。单节点、桥节点、双边回归可用 companion exact checker 复核。


## Lean checkpoint (2026-10-10)

Package: `RequestProject.Parshin.CorrectedArakelov`. The corrected target is the Arakelov self-intersection W; A is kept separate.

`Identities` proves elimination of A from the two supplied geometric equalities, the joint graph-correction formula B=12 lambda-L=(36/7)tau+(3/14)theta-L/7, the bridge coefficient 17/7, and the impossibility of uniformly bounding that positive bridge cost by a constant alone. No sign of G is assumed.

`FiniteBudget` proves the degree-four integer square-mass inequality, exact off-diagonal mass identity, theta <= 3L from finite resistance bounds, the elementary parallel-resistance inequality, and the 13/14 bridge-free cost. Its combined local theorem derives the bound from primitive invariant identities, canonical weights, tau/resistance estimates and epsilon/phi nonnegativity. The 17/7 bridge contribution is then added under a supplied block-additivity identity. Finite nonnegative logarithmic weights and a positive degree normalization preserve these bounds.

These are genuine finite algebra and inequality proofs, but not a construction of polarized metrized graphs or their invariants. Menger/Rayleigh applied to actual graphs, the bridgeless tau theorem, invariant formulas, the bridge genus classification, wedge/additivity and semistable comparison remain explicit geometric obligations. In particular, this checkpoint does not make Theorem II an unconditional theorem about constructed metric graphs.

`GlobalReduction` proves the exact necessary-and-sufficient signed gate retaining B, the sufficient gate obtained from the coarse finite ledger, both target specializations, the delta-F lower-wall consumer, and the modular expression from the explicit index/order, modular-degree and Noether-degree identities. In the specialized sufficient gates the additive constant is tracked: a GS-side constant C yields Arakelov-side constant 4C/7. The note's repeated C symbols can be interpreted as renamed constants; no equality of those constants is silently imposed in Lean.

`Regression` checks every coefficient in the loop, bridge and two-parallel-edge tables by ring identities. The parallel-edge specialization even satisfies B <= (5/7)(a+b), using r <= (a+b)/4. These functions encode the displayed formulas and are not definitions of actual geometric graph invariants.

The actual Gross–Schoen comparison (for the correctly normalized cycle), Arakelov/admissible metric comparison, graph-invariant inputs, arithmetic Noether, modular orders and Wilms lower wall are not declared as axioms. They remain hypotheses for the appropriate consumer theorems. The decisive global signed upper bound on G+Phi_infinity remains unproved. Neither arithmetic BMY nor the full genus-three thickness inequality is claimed.

The supplied finite exact checker was reviewed and rerun: all 499 PASS checks succeeded. It validates coefficient arithmetic and finitely many examples, not the graph theorems or global height bound. Lean verification is separately recorded in the integration receipt and exhaustive recursive axiom audit; no full repository build is claimed.

Validation: 3,107 focused Lake jobs passed; all 53 declarations in four proof modules (including generated declarations) passed the recursive standard-axiom audit.
