# Parshin 原版的下一步：Picard 判别式的椭圆 Szpiro 影子

**2026-10-09，研究迭代。** 以 `ChangweiZhou/arithmetic-cohomology` 的 `codex/parshin-ramification` 及前一轮 `PARSHIN_VERSION_RAMIFICATION_COMPLEMENT` 为起点。**不使用 Robin de Jong 的亏格三模形式或 Petri 除子定理。** 本文的定理 A（椭圆不变量、局部 conductor）、定理 B（不同–缩约结点补偿）和定理 D（函数域 radical）为数学推导；定理 C 中的 Picard 算术比较保留明确的 A0/P0 全局几何条件。随附 Python 仅核验符号代数，不是 Lean 内核证书。

## 0. 研究结论

对于正整数 \(t\)，\(3\nmid t\)，令
\[
C_t:y^3=x^4+x+t,\quad F(t)=\Delta_t=256t^3-27>0,
\quad E_t:Y^2=X^3-4tX+1.
\]

**新桥梁**：\(\Delta_{\min}(E_t)=16\Delta_t\)，\(N(E_t)=2^{f_2(t)}\operatorname{rad}(\Delta_t)\)，其中 \(2\le f_2(t)\le4\)。对于 Picard 的坏素数 \(p\ge5\)，几何缩约结点贡献加上数域 different 贡献，**恰好等于** \(\log p\)，亦即伴随椭圆曲线的局部 conductor 对数。

由此，若 Picard 的厚度加权缺陷 \(A(t)\) 已被严格证明为一致有界，且选用下述 ramification-controlled 稳定化数域 \(L_t\)，则 Parshin 测试系数 \(c_1=3,c_2=3/4\) 的有效性等价于这个特殊椭圆族的**精确指数 6** 的 Szpiro 型估计，\(\Delta_{\min}(E_t)\ll N(E_t)^6\)。这是一个新的障碍辨认，**不是 Szpiro 猜想的证明**；通常的 \(6+\varepsilon\) Szpiro 猜想形式并不直接给出精确指数 6。

## 1. 定理 A：伴随椭圆曲线的最小判别式与 conductor

令 \(A=-4t\), \(B=1\)。短 Weierstrass 不变量公式给出
\[
 c_4=-48A=192t,\qquad c_6=-864B=-864,\qquad
 \Delta_E=-16(4A^3+27B^2)=16(256t^3-27).
\tag{A1}
\]
对 \(3\nmid t\)，\(\Delta_t\) 为奇数且不被 3 整除。此时 \(v_2(\Delta_E)=4<12\)、\(v_3(\Delta_E)=0\)。而对于 \(p\ge5\) 且 \(p\mid\Delta_t\)，我们有 \(p\nmid t\)：因为 \(\Delta_t\equiv-27\pmod p\) 若 \(p\mid t\)。于是 \(c_4(E_t)=192t\) 是 \(p\)-进单位。标准极小模型和 Tate–Kodaira 判据给出在这些坏素数处为 \(I_{k_p}\) **乘法约化**，其中 \(k_p=v_p(\Delta_t)\)，局部 conductor 指数为 1。好的素数 conductor 指数为 0。

任何整系数 Weierstrass 模型的非极小变化都要把判别式阶数至少降低 12；在 2 处阶数仅 4，在 3 处为 0，在其他坏素数 \(c_4\) 为单位。因此给出的模型在所有素数极小，\(\Delta_{\min}(E_t)=16\Delta_t\)。在 2 处约化非良好、非乘法，导子指数 \(f_2(t)\) 为 2、3 或 4（由 Ogg 局部公式 \(f_2\le v_2(\Delta_{\min})=4\)）；因此
\[
\boxed{N(E_t)=2^{f_2(t)}\operatorname{rad}(\Delta_t),\quad 2\le f_2(t)\le4.}
\tag{A2}
\]
还有
\[
 j(E_t)=\frac{442368\,t^3}{256t^3-27}\longrightarrow 1728.
\]
此“伴随”仅由判别式建立，**不声称 \(E_t\) 是 \(\operatorname{Jac}(C_t)\) 的商或具有天然同源关系**。

## 2. 定理 B：缩约结点与数域 different 恰好恢复椭圆 conductor

令 \(L/\mathbb Q\) 为次数 \(N\) 的数域，Picard 在一个有理素数 \(p\ge5\mid\Delta_t\) 之上的所有素点 \(w\) 已呈现 **恰好一个剩余域有理的几何分离结点**，且 \(L_w/\mathbb Q_p\) 为温和分歧。设 \(e_w,f_w\) 分别是分歧指数和剩余次数。在本论文使用的归一化中
\[
R_p=\frac{\log p}{N}\sum_{w\mid p}f_w,\qquad
 d_{L,p}=\frac{\log p}{N}\sum_{w\mid p}f_w(e_w-1).
\]
因为 \(\sum_{w\mid p}e_wf_w=N\)，有精确的数域恒等式
\[
\boxed{R_p+d_{L,p}=\log p=\log N_p(E_t).}\tag{B1}
\]
无须 \(L/\mathbb Q\) 为 Galois 扩张，亦不要求所有 \(e_w\) 相等。若分歧是 wild，令 \(a_w=v_w(\mathfrak D_{L_w/\mathbb Q_p})\)，则更一般地
\[
 R_p+d_{L,p}=\log p+\frac{\log p}{N}\sum_{w\mid p}f_w(a_w-e_w+1).
\tag{B2}
\]
若一个素数处有 \(m_p\) 个几何有理结点，则正确的公式是 \(R_p+m_pd_{L,p}=m_p\log p+m_pS_p^{wild}\)；注意 field discriminant 在原版 Parshin 不等式中并不会自动乘以 \(m_p\)，因此 \(m_p>1\) 时不能直接使用单结点补偿系数。

在 Picard 每个 \(p\ge5\mid\Delta_t\) 的单结点情况下，若 \(L\) 还在其他 \(p\ge5\) 不分歧，则
\[
\boxed{R_{\rm red}(C_t/L)+d_L^{\ge5}=\log\operatorname{rad}(\Delta_t).}\tag{B3}
\]
当 \(p=2,3\) 处 Picard 已潜在好约化，缩约结点为零，故令 \(d_L^{\rm small}=d_{L,2}+d_{L,3}\)，有 \(d_L=d_L^{\ge5}+d_L^{\rm small}\)。

**选择稳定化数域的条件。** 前轮给出的候选
\[
L_t=\mathbb Q(r_1,\dots,r_4,\zeta_3,\sqrt[3]{(r_i-r_j)/2}_{\ i<j},\sqrt[3]2,\sqrt[8]3)
\]
次数 \(\le 24\cdot2\cdot3^6\cdot3\cdot8=839808\)，在 \(p\ge5\) 且 \(p\nmid\Delta_t\) 处不分歧（多项式判别式、Kummer 单位及固定纯根扩张的 étale 判据），在 \(p\ge5\) 处仅有温和分歧。固定 \(2,3\) 上任意次数有界的 \(\mathbb Q_p\) 有限扩张的同构类有限（Krasner 的局部有限性定理）。因此对 \(p=2,3\)，比值 \(a_w/e_w\) 在所有 \([L_{t,w}:\mathbb Q_p]\le839808\) 的局部扩张上一致有界；而 \(d_{L_t,p}/\log p=\sum_w(e_wf_w/N)(a_w/e_w)\)，权重和为 1。**故 \(d_{L_t}^{\rm small}\le C_0\) 确为数论上已证明的推论**，不需要先证明 Picard 的整体稳定模型。**实际 Picard 整体稳定模型在这个具体 \(L_t\) 上的存在、下降和粘合仍是 P0 待完成的几何验收条件**。此外，“次数有界”不意味着一般全局判别式有界；这里只有两个固定小素数，其局部有限性才给出上界。

## 3. 定理 C：原版 Parshin 测试与椭圆 Szpiro 的精确缺陷比较

记 \(D_{\rm thick}=\tfrac16\log\Delta_t\)，并令
\[
A_{\rm Pic}(t)=W_{\rm Ar}(C_t)-3(D_{\rm thick}+\delta_F(C_t)).
\]
前面 Picard 工作形成了 \(A_{\rm Pic}(t)=O(1)\) 的数学证明路线；**其所有 scheme/sheaf/metric 前提并未得到端到端 Lean 认证**。以下采用它作为明确的前提，且 \(\delta_F(C_t)=O(1)\) 来自平滑复参数族的紧致性。

Parshin 原版亏格三的待证式为
\[
W_{\rm Ar}\le c_1(R_{\rm red}+\delta_F)+4c_2d_L+c_3,
\]
其中 \(c_1,c_2,c_3\) 应为对所有曲线和数域统一的绝对常数。令左减右（不含 \(c_3\)）为 \(T_{c_1,c_2}(t,L)\)，将 (B3) 代入，**精确地**得到
\[
\boxed{\begin{aligned}
T_{c_1,c_2}(t,L)={}&A_{\rm Pic}(t)+(3-c_1)\delta_F(C_t)
+\tfrac12\log\Delta_t-c_1\log\operatorname{rad}(\Delta_t)\\
&+(c_1-4c_2)d_L^{\ge5}-4c_2d_L^{\rm small}.
\end{aligned}}\tag{C1}
\]
尤其取 \(c_1=3,c_2=3/4\)，坏素数 different **精确抵消**：
\[
\boxed{T_{3,3/4}(t,L)=A_{\rm Pic}(t)+\tfrac12\log\Delta_t-3\log\operatorname{rad}(\Delta_t)-3d_L^{\rm small}.}\tag{C2}
\]
现在定义伴随椭圆族的 **精确指数 6 Szpiro 缺陷**
\[
 S_E(t)=\frac12\log|\Delta_{\min}(E_t)|-3\log N(E_t).
\]
由 (A1)–(A2) 严格得出
\[
\boxed{T_{3,3/4}(t,L)=S_E(t)+A_{\rm Pic}(t)
+(3f_2(t)-2)\log2-3d_L^{\rm small}.}\tag{C3}
\]
若 \(A_{\rm Pic}(t)\) 和 \(d_{L_t}^{\rm small}\) 一致有界，则
\[
T_{3,3/4}(t,L_t)=S_E(t)+O(1).
\]
所以，对这一专门的 Picard 测试族，**存在统一常数 \(c_3\)** 使系数 \((3,3/4,c_3)\) 的 Parshin 原版不等式成立，当且仅当
\[
\boxed{|\Delta_{\min}(E_t)|\ll N(E_t)^6}\tag{C4}
\]
对此椭圆子族一致成立。这里的 “当且仅当” 有明确的 P0 和 Picard 厚度比较前提，且并非对全部椭圆曲线成立的 Szpiro 猜想。

更一般，若 \(c_1,c_2>0\) 且对上述 \(L_t\) 的 Parshin 式具有统一 \(c_3\)，则 \(0\le d_L^{\ge5}\le\log\rad\Delta_t\) 给出
\[
\boxed{\Delta_t\ll \operatorname{rad}(\Delta_t)^{2\max\{c_1,4c_2\}}.}\tag{C5}
\]
反向地，若已有 \(\Delta_t\ll\rad(\Delta_t)^B\)，则 \(2\min\{c_1,4c_2\}\ge B\) 足以推出该族的 Parshin 不等式（取足够大的 \(c_3\)，并继续假设 A/P0）。这是一个非对称的必要/充分阈值，不可把 max/min 混淆。

## 4. 为什么还没有证明完整 Parshin：与已有数论界的差距

通常的 Szpiro 猜想对全体椭圆曲线只预测 \(|\Delta_{\min}|\ll_\varepsilon N^{6+\varepsilon}\)，并不自动推出指数恰为 6 的常数界。对于本族 \(E_t\)，这甚至已经是一个很强的算术问题。已发表的 Cuevas Barrientos–Pasten (arXiv:2504.15971, 2026 version) 研究一个参数的椭圆族，并获得次指数的无条件控制，但不足以给出 \(\log\Delta_t\ll\log N(E_t)\)；它不能替代 (C4)。参见 https://arxiv.org/abs/2504.15971 。Szpiro 标准形式参见 https://encyclopediaofmath.org/wiki/Szpiro%27s_conjecture 。

相反，若使用尚未证明的 abc 猜想，在互素三项
\(27+\Delta_t=256t^3\) 上有 \(\rad(27\cdot256t^3\cdot\Delta_t)\le6t\rad\Delta_t\)，因而对任意 \(\varepsilon>0\)
\[
\rad(\Delta_t)\gg_\varepsilon t^{(2-\varepsilon)/(1+\varepsilon)},
\]
相应 \(\Delta_t\ll_\eta\rad(\Delta_t)^{3/2+\eta}\)。**这是条件性上界，并不是本项目已经证明的结论**，同时显示本族的指数 6 比 abc 预言的 \(3/2+\eta\) 弱得多。

可先验证的真实子族：只要 \(\Delta_t\) 为六次幂自由（\(v_p(\Delta_t)\le5\)），就有 \(\Delta_t\le\rad(\Delta_t)^5\)；尤其当 \(\Delta_t\) 平方自由时 \(\rad\Delta_t=\Delta_t\)。由于 \(F(t)\) 是无固定平方因子的不可约三次多项式（例如 \(F(1)=229, F(2)=2021\) 互素），Hooley 对三次多项式的平方自由值定理提供正密度的这类 \(t\)（亦可在 \(3\nmid t\) 的同余类里应用）。这是无条件的数论子族结果；对这些曲线的 Parshin 算术不等式仍需以 Picard A/P0 的几何比较为前提。文献：https://www.mpim-bonn.mpg.de/node/7715 。

## 5. 无条件的函数域对照：导数为何不能控制数域的深接触？

令 \(k\) 为特征 0 的域，\(P(X)\in k[X]\) 非常数，\(d=\deg P\ge1\)，\(G(X)=256P(X)^3-27\)。则 \(\gcd(P,G)=1\)，且
\[
G'=768P^2P',\quad \gcd(G,G')=\gcd(G,P')
\]
（首一归一化下）。\(\deg P'=d-1\)，所以
\[
\boxed{\deg\operatorname{rad}(G)=\deg G-\deg\gcd(G,G')\ge 2d+1.}\tag{D1}
\]
这在函数域上立即给出远强于“指数 6”的 radical 节省，完全不依赖模形式或 Mason–Stothers。该估计在包含 \(\alpha^3=27/256\) 的代数闭包上可达等号：取 \(P(X)=X^d+\alpha\)，则 \(G\) 在 \(X=0\) 有重数 \(d\)，其余两个根的原像一般各 \(d\) 个，故 \(\deg\rad G=2d+1\)。

整数情形完全不同：对于 \(p\ge5\mid F(t)\)，\(F'(t)=768t^2\) 为 \(p\)-进单位，但 Hensel 引理仍允许 \(v_p(F(t))\) 任意大。因而函数域中的“重根强迫导数同时消失”**不能**用来控制整数值的高次 \(p\)-进整除性。这是 Picard Hensel 高接触塔及 moving-prime 障碍的机制解释。

## 6. 改进后的 Parshin 工作顺序

**P0（几何/数域完成）**：在选定 \(L_t\) 上全局实现稳定模型，检查局部化、下降、Hodge/Petri、不同及度量；证明 \(d_{L_t}^{\rm small}\le C_0\) 并验证每个 \(p\ge5\) 恰好一个缩约结点。把这些作为具体 Lean producer，不再仅在记录中假设。

**P1（真正新数学）**：研究伴随椭圆曲线 \(E_t\) 的判别式–conductor 比，即 \(\tfrac12\log\Delta_{\min}(E_t)-3\log N(E_t)\)。首先证明受控子族的界，并尝试利用 \(c_6=-864\) 固定、\(j(E_t)\to1728\)、整点 \((0,1)\) 等特殊结构寻找比一般 Szpiro 更强的结论。**不得把 2025/2026 已知次指数界称为多项式 Szpiro**。

**P2（一般亏格）**：对 \(g\ge4\) 引入 Petri kernel determinant；非超椭圆族和超椭圆族须分支处理。维数差为 \((g-2)(g-3)/2\)。

**P3（解析/度量）**：使用已有挠率及 Deligne 研究成果，在非紧模空间完成统一、单侧且保留 field-cost 的估计。

**终止判断：** Picard 局部机制已经足够成熟，继续证明只带条件性矩阵的定理收益很低。Parshin 原版面临的是一个明确的椭圆 Szpiro/radical 型全局障碍；当前数学文献尚未提供能使 (C4) 自动成立的结论。
