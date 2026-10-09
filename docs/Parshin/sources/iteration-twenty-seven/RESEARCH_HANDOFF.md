# Genus 3 / Parshin：新一轮数学迭代

这次我没有继续让 Codex 扩充形式化代码，而是独立研究了此前确定的四条路线，并重点检查双圆锥族的几何结构、素数 \\(2\\) 处的障碍，以及能否真正得到算术自交数估计。

本轮最重要的发现：此前认为必须逐一构造的 \\(2\\)-adic 稳定模型，可能并不是证明无限族渐近定理所必需的。

利用稳定曲线模空间的紧致化及 Hodge 线丛的非阿基米德模型度量，可以通过一个统一的紧致性论证控制素数 \\(2\\) 的贡献。这可能直接打通此前预测的

\\[ \boxed{ W(C_N)-3D(C_N)=-68\log N+O(1). } \\]

下面区分我已经完成的代数证明、需要调用的经典几何定理，以及尚待严格衔接的地方。

## 一、Priority 1：实际算术四次曲线的结构

考虑

\\[ F_N=N^2(XZ-Y^2)^2-(X^4+Y^4+Z^4) \\]

及其射影模型

\\[ \mathscr X_N= \operatorname{Proj} \frac{\mathbb Z[X,Y,Z]}{(F_N)}. \\]

### 命题 1：整数上的典范层及 Petri 乘法可以直接确定

对于这个平面四次曲线模型，有

\\[ \boxed{ \omega\_{\mathscr X_N/\mathbb Z} \simeq\mathcal O\_{\mathscr X_N}(1). } \\]

理由是：

1. \\(F_N\\) 的 \\(X^4\\) 系数恒为 \\(-1\\)，因此它在任何素数模掉以后都不是零多项式。对应的相对 Cartier 除子在 \\(\mathbb Z\\) 上平坦。
2. 它是 \\(\mathbb P^2\_{\mathbb Z}\\) 中的四次超曲面，因此是相对 Gorenstein 曲线。
3. 相对伴随公式给出 \\[ \omega\_{\mathscr X_N/\mathbb Z} =(\omega\_{\mathbb P^2/\mathbb Z}\otimes\mathcal O(4))|{\mathscr X_N} =\mathcal O{\mathscr X_N}(1). \\]

再利用射影空间上的标准短正合列

\\[ 0\longrightarrow\mathcal O\_{\mathbb P^2}(k-4) \longrightarrow\mathcal O\_{\mathbb P^2}(k) \longrightarrow\mathcal O\_{\mathscr X_N}(k) \longrightarrow0, \\]

取 \\(k=1,2\\)，得到

\\[ \boxed{ H^0(\mathscr X_N,\omega)\cong\mathbb Z^3,\qquad H^0(\mathscr X_N,\omega^2)\cong\mathbb Z^6. } \\]

而且乘法映射

\\[ \boxed{ \operatorname{Sym}^2 H^0(\mathscr X_N,\omega) \xrightarrow{\sim} H^0(\mathscr X_N,\omega^2) } \\]

在整数上就是同构，不需要反演 \\(2\\)。

这并不是把坐标商空间假定为 Hodge 空间，而是直接利用真实算术曲线的相对伴随和上同调正合列得到的结论。

这也解决了此前 Iteration XVIII–XIX 留下的一项重要数学识别问题。不过有一个限制：上述结论属于平面模型 \\(\mathscr X_N\\)。在素数 \\(2\\) 处，它未必就是稳定模型，所以还不能立即认定这组 \\(\mathbb Z\\)-基就是最终的稳定 Hodge 格。

## 二、Priority 2：奇素数处的稳定模型可以直接解决

我进一步从偏导数出发，重新检查了 \\(C_N\\) 在各个奇素数处的退化，而不只是引用 GitHub 的节点分类。

令

\\[ n=N^2,\quad Q=XZ-Y^2,\quad F_n=nQ^2-X^4-Y^4-Z^4. \\]

对于剩余特征不等于 \\(2,3\\) 的域，奇点必须满足

\\[ \begin{aligned} nQZ&=2X^3,\\\ nQX&=2Z^3,\\\ Y(nQ+Y^2)&=0. \end{aligned} \\]

分 \\(Y=0\\)、\\(Y\ne0\\) 两种情况消元，可得：

\\[ \boxed{ n\in\left\\{2,1,\frac23,-2\right\\}. } \\]

这与 GitHub 的 Ciani critical-support 计算一致，但这里还可以直接确定奇点的几何性质。

| 退化参数       | 特殊纤维             | 节点数 |
| ---------- | ---------------- | --- |
| \\(n=2\\)  | 四条一般位置的直线        | 6   |
| \\(n=1\\)  | 不可约、有一个普通节点的四次曲线 | 1   |
| \\(3n=2\\) | 两条光滑二次曲线横截于四点    | 4   |
| \\(n=-2\\) | 不可约、有两个普通节点的四次曲线 | 2   |

例如 \\(n=2\\) 时，有完全显式的分解：

\\[ F_2= \bigl(Y^2-(X+Z)^2\bigr) \bigl(Y^2-(X-Z)^2\bigr). \\]

四条直线两两相交，恰好形成 \\(K_4\\) 对偶图。

当 \\(n=1\\) 时，唯一奇点为 \\([0:1:0]\\)，在局部坐标 \\(Y=1\\) 下，方程最低次部分是 \\(-2XZ\\)，所以是普通节点。

在另外两种情况中也可以直接证明横截性。尤其重要的是，每个奇点处 \\(Q\ne0\\)，因此

\\[ \frac{\partial F_n}{\partial n}=Q^2 \\]

是单位。这说明参数 \\(n\\) 的变化确实给出了横截于节点判别式的平滑方向。局部平滑厚度便是相应参数因子的 \\(p\\)-adic 阶。

由于 \\(N\equiv3\pmod{24}\\)，在 \\(p=3\\) 时有 \\(N\equiv0\\)，特殊纤维就是光滑的 Fermat quartic。其余坏奇素数的四类因子互不碰撞。

因此，通过普通节点局部标准形及稳定曲线定义，可以得到：

奇素数处的平面模型本身就是稳定曲线模型。 不必再构造另一套稳定模型。

这带来两个结论。

第一，奇素数处的稳定边界可以真正写成

\\[ \boxed{ D\_{\mathrm{odd}}(C_N) = 6\log(n-2) +\log\frac{n-1}{8} +4\log(3n-2) +2\log(n+2). } \\]

于是

\\[ \boxed{ D\_{\mathrm{odd}}(C_N) =26\log N+4\log3-3\log2+o(1). } \\]

第二，更重要的是：奇素数处的稳定 Hodge 格就是已经构造的平面模型的整数格。因此那里没有额外的 Hodge 基变换指数。

这比之前仅仅计算判别式强得多：我们不仅得到了局部节点数字，还识别了真实的稳定上同调格。

## 三、关键新思路：不用逐一构造 \\(2\\)-adic 稳定模型

以前的研究路线要求先证明素数 \\(2\\) 处的稳定约化、节点厚度、Hodge 格指数分别有界。这当然可行，但可能需要大量小特征几何。

实际上，我们目前只需要它们的一致有界性，不需要知道每一个 \\(N\\) 的精确值。

### 命题 2：素数 \\(2\\) 处的稳定边界和 Hodge 格修正一致有界

考虑紧集

\\[ U=\\{u\in\mathbb Z_2:u\equiv3\pmod8\\}. \\]

所有研究对象的参数 \\(N\\) 都属于 \\(U\\)。

设 \\(n=u^2\\)。则

\\[ n\equiv9\pmod{16}, \qquad v_2(n-1)=3. \\]

直接看上一节的奇点条件：

\\[ n\in\left\\{2,1,\frac23,-2\right\\}. \\]

这四个数没有一个能够等于 \\(u^2\\)，因为 \\(u^2\equiv9\pmod{16}\\)。所以 \\(U\\) 中的每个参数在 \\(\mathbb Q_2\\) 上都定义光滑的 genus-three 曲线。

关键在于：这给出了一个从紧致 \\(2\\)-adic 参数集到光滑曲线模空间的连续族。

使用 Deligne–Mumford 稳定曲线紧致化

\\[ \overline{\mathcal M}\_3/\mathbb Z_2, \\]

考虑其 Hodge 线丛

\\[ \lambda=\det f\_\*\omega \\]

和边界除子线丛 \\(\mathcal O(\Delta)\\)。

这两者都有由整数模型诱导的非阿基米德模型度量；模型度量的连续性是标准理论，稳定曲线模空间及 Hodge 线丛的构造也是经典结果。

[image](https://www.google.com/s2/favicons?domain=https://doi.org\&sz=32)

Cambridge Core

+2



由相对伴随得到的三个平面留数微分，在整个 \\(U\\) 上给出泛纤维 Hodge 行列式线的非零截面 \\(s\_{\mathrm{plane}}(u)\\)。

因此，

\\[ u\longmapsto -\log\\|s\_{\mathrm{plane}}(u)\\|\_{2,\mathrm{st}} \\]

是 \\(U\\) 上有界的连续函数。它度量的正是稳定 Hodge 格与平面模型 Hodge 格之间的局部指数差异。

同样，光滑曲线模空间上边界除子的典范截面处处非零。其模型度量给出的局部稳定边界贡献也在 \\(U\\) 上有界。

于是得到

\\[ \boxed{ \left|\text{2-adic Hodge 格修正}\right|\le C_1, \qquad 0\le D_2(C_N)\le C_2, } \\]

其中常数与 \\(N\\) 无关。

这里使用的是经典模空间与模型度量理论的数学推论，不是 GitHub 已经形式化的定理。严格书写时，需要把模空间堆栈上的线丛度量、有限扩域后的规范化阶数和稳定边界厚度之间的对应作为明确引理。

这一论证的价值在于：它避开了逐个求出特征 \\(2\\) 下的稳定模型。近年的小特征平面四次曲线约化研究恰好说明，这种显式分类可能相当繁琐。

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arxiv.org

+1



因而 \\(2\\)-adic 障碍从“需要完整分类”缩小为“需要严密引用并应用一个标准模型度量的有界性引理”。

## 四、合并后的结果：一个有望直接成立的无限族定理

现在处理阿基米德部分。

令

\\[ s=\frac1N. \\]

考虑加权射影空间 \\(\mathbb P(1,1,1,2)\\) 中的曲线族

\\[ \begin{cases} XZ-Y^2=sW,\\\ W^2=X^4+Y^4+Z^4. \end{cases} \\]

当 \\(s\ne0\\) 时消去 \\(W\\)，恰好得到 \\(C_N\\)。

当 \\(s=0\\) 时，令

\\[ X=u^2,\qquad Y=uv,\qquad Z=v^2, \\]

得到

\\[ W^2=u^8+u^4v^4+v^8. \\]

右边是一个无重根八次齐次多项式，因此极限是光滑的 genus-three 双曲线，不是奇异曲线。

这是整个证明的关键：在无穷处，\\(N\to\infty\\) 对应一族光滑曲线趋于光滑的双曲极限。

### 命题 3：Hodge Gram 行列式的精确增长阶

设 \\(G\_{\mathrm{plane}}(N)\\) 是三个平面典范留数微分构成的 Hodge Gram 矩阵。

在局部坐标中，相对 Jacobian 计算给出

\\[ \omega_i^{\mathrm{plane}}(N) =\frac1N\eta_i(1/N), \\]

其中 \\(\eta_1(s),\eta_2(s),\eta_3(s)\\) 构成光滑加权族在 \\(s=0\\) 附近的全纯 Hodge 标架。

所以

\\[ \det G\_{\mathrm{plane}}(N) =N^{-6}\det G\_{\eta}(1/N). \\]

因为极限曲线光滑，而极限标架非退化，

\\[ \det G\_\eta(s)\longrightarrow c>0. \\]

于是

\\[ \boxed{ \det G\_{\mathrm{plane}}(N) =cN^{-6}(1+o(1)). } \\]

进一步，Faltings delta 在光滑复曲线模空间内部连续，因此

\\[ \boxed{\delta_F(C_N)=O(1).} \\]

将上一节的 \\(2\\)-adic 有界性与奇素数处的稳定 Hodge 格识别合并，便得到

\\[ \boxed{ h_F(C_N)=3\log N+O(1). } \\]

这里的 \\(h_F\\) 是稳定 Faltings 高度，所有固定的度量规范差异只影响 \\(O(1)\\) 项。

### 推论：此前的 \\(-68\\) 系数可以从经典定理推出

取标准算术 Noether 公式

\\[ 12h_F(C_N) = W(C_N)+D(C_N)+\delta_F(C_N)-12\log(2\pi), \\]

这里 genus \\(g=3\\)，并采用该公式的 Faltings 度量规范。这个公式是已知的经典算术曲面定理，并不要求我们首先在 Lean 中重新证明它。

[image](https://www.google.com/s2/favicons?domain=https://wiki.epfl.ch\&sz=32)

wiki.epfl.ch

+1



此前已经得到

\\[ \begin{aligned} h_F(C_N)&=3\log N+O(1),\\\ D(C_N)&=26\log N+O(1),\\\ \delta_F(C_N)&=O(1). \end{aligned} \\]

代入便有

\\[ \begin{aligned} W(C_N) &=12(3\log N)-26\log N+O(1)\\\ &=10\log N+O(1). \end{aligned} \\]

因此

\\[ \boxed{ W(C_N)-3D(C_N) =-68\log N+O(1). } \tag{★} \\]

这是本轮最实质性的数学推进。

此前 GitHub Iteration XXI 把 (★) 写成了需要五组独立数值假设的条件性命题。现在，奇素数处的实际模型、阿基米德 Hodge 伸缩和 \\(2\\)-adic 模空间紧致性提供了一条从标准经典定理出发的证明路线。

我的判断是：(★) 已经具有完整数学证明的基本结构，不需要等待 Codex 完成通用 DRR 或 Quillen 理论。

但我还不会把它称为已经独立核验并准备发表的最终定理。需要最后严格核对的是模空间堆栈上 \\(\lambda\\) 和边界除子的模型度量，是否按所用归一化准确给出有限扩域后的稳定 Hodge 指数和节点厚度。这是一个具体、局部的经典几何引理，而不再是整个 genus-three BMY 问题。

对单个实际例子，取 \\(N=3\\)，已经可以精确得到

\\[ D\_{\mathrm{odd}}(C_3) =6\log7+8\log5+2\log11, \\]

不再只是模拟数值。素数 \\(2\\) 的有限修正另行保留。

## 五、同样可以得到 epsilon 的全局渐近

此前已经计算奇素数处

\\[ E\_{\mathrm{odd}}(C_N)=7\log N+O(1). \\]

现在也可以绕过对每个 \\(2\\)-adic 稳定图的显式计算。

对于任意固定 genus-three 稳定图，\\(\varepsilon\_\Gamma(\ell)\\) 关于边长连续、一阶齐次，并且在边收缩时与相应收缩图的值兼容。这样的连续性有经典文献支持。

[image](https://www.google.com/s2/favicons?domain=https://www.sciencedirect.com\&sz=32)

ScienceDirect



genus 3 只有有限种稳定图组合类型。因此，在归一化条件 \\(\sum_e\ell_e=1\\) 下，所有可能的 epsilon 值存在统一上界。由齐次性，存在一个仅依赖 genus 3 的常数 \\(C_3\\)，使

\\[ 0\leq\varepsilon\_\Gamma(\ell) \leq C_3\sum_e\ell_e. \\]

既然上一节的模空间论证已经给出 \\(D_2(C_N)=O(1)\\)，便有

\\[ E_2(C_N)=O(1). \\]

所以还可推出

\\[ \boxed{ E\_{\mathrm{st}}(C_N)=7\log N+O(1). } \\]

这给出了第三个可检验的渐近系数。

双圆锥无限族：本轮导出的渐近结构

稳定 Faltings 高度

# \\(3\log N\\)

稳定节点边界

# \\(26\log N\\)

Epsilon 修正

# \\(7\log N\\)

算术典范自交数

# \\(10\log N\\)

各式均附有 \\(O(1)\\) 余项。有限处的一致有界性使用经典稳定模空间模型度量；尚待将这一标准几何步骤精确书面化。

这三个独立的系数 \\(3,26,7\\) 也为以后核对 admissible pairing 与普通 Arakelov pairing 的规范提供了有价值的检验。

## 六、Priority 3：寻找一般 adelic 机制，是否有所突破？

这里必须承认：本轮没有证明新的普遍单侧不等式。

但是现在能更准确地判断什么样的机制值得研究。

GitHub 最新的 [Iteration XXVI](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/GENUS3_ITERATION26_2026-10-08.md) 给出一个非常有用的反例模型。考虑

\\[ P_N=[N:1]\in\mathbb P^1(\mathbb Q). \\]

在无穷处，归一化后第一个坐标的范数满足

\\[ \frac{N}{\sqrt{N^2+1}}\geq\frac1{\sqrt2}. \\]

然而

\\[ h(P_N)=\log N\longrightarrow\infty. \\]

原因是整数坐标 \\(N\\) 在所有有限处的贡献必须与无穷处一起计算：

\\[ \sum\_{p\mid N}v_p(N)\log p=\log N. \\]

这揭示了一种必须避免的错误证明策略：

> 在每个局部独立选择看起来最优的截面，然后把这些局部最优值相加。

局部最优截面未必来自同一个全局有理截面，因此不一定满足我们所需的算术高度比较。

这与以前的 Prym kernel lower-bound 障碍、Fermat gauge regression 以及 Horikawa 指数问题是一致的。

我建议下一轮研究一个更明确的问题：

能否为真正的全局 Hodge 或模形式截面建立一个同时控制有限处格指数与无穷处范数的单侧估计？

这才可能产生新的 Parshin 型机制。已经得到的超可加性、图论下界和有限维投影恒等式都不能代替这一估计。

此外，我们现在得到的双圆锥族并非接近系数 \\(3\\) 的临界例子。事实上，若上述渐近定理成立，

\\[ \frac{W(C_N)}{D(C_N)} \longrightarrow \frac{10}{26} =\frac5{13}. \\]

这距离 \\(3\\) 相当远。

所以双圆锥族适合证明方法可以端到端工作，却不是寻找最优 BMY 系数的理想测试族。下一阶段应该主动寻找 \\(W/D\\) 更大的家族，尤其是有限稳定边界相对较小、但 Hodge 高度较大的例子。

## 七、Priority 4：Parshin ramified-cover 路线还不能直接关闭

这里有一个简单但重要的量词问题。

假设从 genus-three 曲线 \\(C\\) 构造次数 \\(d>1\\) 的分歧覆盖

\\[ Y\longrightarrow C. \\]

Riemann–Hurwitz 给出

\\[ 2g(Y)-2=4d+R, \\]

其中 \\(R\geq0\\) 是总分歧次数。因此

\\[ \boxed{ g(Y)=1+2d+\frac R2. } \\]

特别地，只要覆盖非平凡，就有 \\(g(Y)\ge5\\)；如果存在分歧，则 \\(g(Y)\ge6\\)。

所以，即使我们最终证明了所有 genus-three 曲线的 BMY 型不等式，也不能直接把这个结果用于 Parshin 从 genus three 出发构造的更高 genus 分歧覆盖。

Parshin 原始论文 §3 使用的是对所构造覆盖曲线适用的统一假设；覆盖后的 genus 由原 genus 和覆盖次数共同决定。

这意味着未来有两种不同的推广目标：从 genus-three 的具体机制发展出适用于相应更高 genus 的定理，或者寻找一种不要求对覆盖后的整个高 genus 曲线重新应用 BMY 的替代转移办法。

目前还不能声称这一步已被现有形式化框架解决。

## 八、这轮之后我的实际建议

目前四条路线的进展可以重新排列：

| 方向                     | 本轮结果                            | 下一步                         |
| ---------------------- | ------------------------------- | --------------------------- |
| Priority 1：实际算术四次曲线    | 直接证明相对典范层、两个 Hodge 模块和 Petri 乘法 | 完成经典几何引用审计                  |
| Priority 2：双圆锥无限族      | 导出 \\(3,26,7,10,-68\\) 的一致渐近结构  | 严格核对 \\(2\\)-adic 模型度量引理及规范 |
| Priority 3：新 adelic 机制 | 明确排除独立局部最优化策略                   | 寻找真正全局的单侧截面范数估计             |
| Priority 4：Parshin 转移  | 通过 Riemann–Hurwitz 明确 genus 跃迁  | 暂不展开端到端形式化                  |

我认为本轮最值得跟进的不是进一步计算 \\(N=3,27,51\\) 等例子，而是完成一个精确的数学引理：

\\[ \boxed{ \begin{gathered} \text{在避开判别式零点的紧致 }p\text{-adic 参数族中，}\\\ \text{稳定 Hodge 格与给定代数标架的差异，}\\\ \text{以及稳定边界的局部贡献，均一致有界。} \end{gathered} } \\]

一旦把这个引理的堆栈版本、有限扩域归一化和模型度量连续性完整核实，本轮对 \\(C_N\\) 的论证就可以整理成一篇独立的数学证明，而不是继续停留在 GitHub 的条件性 `FamilyGate` 上。

这是我对本轮工作的结论：我们第一次找到了一条可能无需完整构造 \\(2\\)-adic 稳定模型、也无需自行证明通用 DRR，就能得到实际无限族算术自交渐近公式的路线。

但它仍然只是 Parshin 原始问题的一个成功特殊族。一般性的 adelic 单侧不等式仍是下一阶段真正需要创造新数学的地方。