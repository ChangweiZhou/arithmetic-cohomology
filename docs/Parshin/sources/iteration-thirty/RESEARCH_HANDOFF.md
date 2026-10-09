# Genus 3 / Parshin：谨慎迭代

这一轮重新检查后，我建议保留双圆锥族的研究目标，但调整证明的关键路径。此前我们试图先证明

\\[ h_F(C_N)=3\log N+O(1), \\]

再借助算术 Noether 公式得到 \\(W-3D\\) 的渐近式。实际上，genus 3 的 Horikawa 理论允许一条更短的路线，避免先完成全部积分 Hodge 度量比较。

研究对象仍是

\\[ C_N:\quad N^2(XZ-Y^2)^2=X^4+Y^4+Z^4, \qquad N\equiv3\pmod{24}. \\]

## 1. 奇素数处可以得到比以前更强的结论

设

\\[ n=N^2,\quad Q=XZ-Y^2,\quad F_n=nQ^2-(X^4+Y^4+Z^4). \\]

我独立重新核对了其代数因子及局部 Jacobian 条件。对于相关的奇素数，特殊纤维的四类退化参数为

\\[ n=2,\quad n=1,\quad 3n=2,\quad n=-2. \\]

这里需要修正上一轮的一个符号错误：

\\[ \boxed{ F_2= \bigl(Y^2-(X+Z)^2\bigr) \bigl(Y^2+(X-Z)^2\bigr). } \\]

第二个因子是加号。在代数闭域中它仍分解成四条一般位置直线，构成 \\(K_4\\) 对偶图。

另外，所有这些节点处 \\(Q\ne0\\)，所以

\\[ \frac{\partial F_n}{\partial n}=Q^2 \\]

是局部单位。结合普通节点的非退化二次型，节点平滑厚度就是相应判别式因子的 \\(p\\)-adic 阶。

对 \\(N\equiv3\pmod{24}\\)，奇素数处的四类退化不相互碰撞，且 \\(p=3\\) 处光滑。因此平面模型在这些奇素数处就是稳定模型。

而对于稳定平面四次曲线，相对伴随公式给出

\\[ \omega\simeq\mathcal O(1),\qquad f\_\*\omega\simeq\mathbb Z_p^3,\qquad f\_\*\omega^2\simeq\mathbb Z_p^6. \\]

由于四次方程在次数二以下没有关系，

\\[ \operatorname{Sym}^2(f\_\*\omega) \xrightarrow{\sim} f\_\*\omega^2. \\]

于是一个过去没有充分利用的结论出现了：

\\[ \boxed{ \operatorname{Ind}\_p(C_N)=0 \quad\text{对所有奇素数 }p. } \\]

这里 \\(\operatorname{Ind}\_p\\) 是积分 Petri 映射余核的 Horikawa 长度。这是从实际稳定平面模型、相对伴随和上同调推导的结论，而不只是形式化的六维线性代数。

Robin de Jong 的 Proposition 9.3 和 9.6 正好把这个余核长度与模形式 \\(\chi'\_{18}\\)、稳定边界和超椭圆除子联系起来。

[image](https://www.google.com/s2/favicons?domain=https://springerlink.fh-diploma.de\&sz=32)

Springer Nature Link

+1



这意味着：对于我们的无限族，所有可能的有限处 Horikawa 修正实际上都集中在素数 \\(2\\)。

与此同时，奇素数处没有 separating nodes，因此

\\[ D\_{0,\mathrm{odd}}(C_N) = 6\log(n-2) +\log\frac{n-1}{8} +4\log(3n-2) +2\log(n+2), \\]

从而

\\[ \boxed{ D\_{0,\mathrm{odd}}(C_N)=26\log N+O(1). } \\]

这使剩余的算术问题比此前小得多。

## 2. 更短的关键引理：素数 \\(2\\) 只需控制一个模形式范数

de Jong 在 On the height of Gross–Schoen cycles in genus three 中证明，对于稳定的 genus-three 曲线，

\\[ \operatorname{ord}\_v(\chi'\_{18}) =2\operatorname{Ind}\_v+2\delta_v. \\]

其中 \\(\operatorname{Ind}\_v\ge0\\) 是 Horikawa 长度，\\(\delta_v\ge0\\) 是稳定节点厚度。该等式来自实际的 Petri 余核和 Mumford 行列式构造。

[image](https://www.google.com/s2/favicons?domain=https://springerlink.fh-diploma.de\&sz=32)

Springer Nature Link



这给出了一个比上一轮更有效的观察：

\\[ \boxed{ \operatorname{ord}\_2(\chi'\_{18})\le C \quad\Longrightarrow\quad \operatorname{Ind}\_2\le C/2,\quad \delta_2\le C/2. } \\]

因此，不需要分别构造 Hodge 格指数上界和稳定边界上界。只要能在素数 \\(2\\) 处统一控制一个真正的模形式截面 \\(\chi'\_{18}\\)，两个问题就同时解决。

### 为什么这个模形式范数应该有界？

令

\\[ U=3+8\mathbb Z_2. \\]

这是一个紧致的 \\(2\\)-adic 参数集。对每个 \\(u\in U\\)，都有

\\[ u^2\equiv9\pmod{16}, \\]

因此参数避开所有四个特征零奇异值。于是 \\(C_u/\mathbb Q_2\\) 始终是光滑、非超椭圆 genus-three 曲线。

考虑对应的解析模空间映射

\\[ U\longrightarrow\mathcal M_3(\mathbb Q_2). \\]

在稳定曲线模空间的适当积分模型上，\\(\chi'\_{18}\\) 是 Hodge 线丛第十八次幂的全局截面。它在这些非超椭圆泛纤维上处处不为零。

现在若把稳定模型定义的非阿基米德范数写为

\\[ f(u)=\\|\chi'\_{18}(C_u)\\|\_{2,\mathrm{model}}, \\]

则所需的结论只是

\\[ \boxed{ f:U\longrightarrow\mathbb R\_{>0} \text{ 连续。} } \\]

一旦证实这一点，紧致性立即给出

\\[ 0<\min_U f\le\max_U f<\infty. \\]

而 \\(-\log f(u)\\) 正是按扩域分歧指数归一化后的局部模形式阶数乘以 \\(\log2\\)。

由此同时控制稳定节点厚度和 Horikawa 指数。

这里所用的两项经典基础有明确来源：de Jong 证明了 \\(\chi'\_{18}\\) 的全局积分除子公式；Gubler–Martin 给出了代数/形式模型度量的连续性理论。

[image](https://www.google.com/s2/favicons?domain=https://springerlink.fh-diploma.de\&sz=32)

Springer Nature Link

+1



剩余的精确技术点是把后者应用到稳定曲线模空间堆栈，证明模型范数与归一化的局部阶数一致。因为 \\(\overline{\mathcal M}\_3\\) 是堆栈而不只是一个固定的射影概形，不能直接省略这一衔接。

这已经把素数 \\(2\\) 的问题压缩成了一个非常明确的经典几何引理。

## 3. 用同一个 \\(\chi'\_{18}\\) 同时计算高度和自交数

真正值得保留的，是下面这条缩短后的证明链。

de Jong 还给出了稳定 Faltings 高度的模形式表达式：

\\[ 18h_F(C) = \sum\_{p<\infty} \operatorname{ord}\_p(\chi'\_{18})\log p -\log\\|\chi'\_{18}(C)\\|\_{\mathrm{Hdg},\infty}, \\]

在需要有限扩域取得稳定约化的地方，各项按扩域次数归一化。

[image](https://www.google.com/s2/favicons?domain=https://springerlink.fh-diploma.de\&sz=32)

Springer Nature Link



现在代入这个特定曲线族。

奇素数贡献。 由于积分 Petri 映射为同构，

\\[ \begin{aligned} \sum\_{p\text{ odd}} \operatorname{ord}\_p(\chi'\_{18})\log p &=2D\_{0,\mathrm{odd}}(C_N)\\\ &=52\log N+O(1). \end{aligned} \\]

无穷处贡献。 在加权模型

\\[ XZ-Y^2=sW,\qquad W^2=X^4+Y^4+Z^4 \\]

中，\\(s=0\\) 是光滑超椭圆曲线。其 Petri 映射在二次典范截面上的唯一非平凡关系为

\\[ XZ-Y^2=sW. \\]

因此 Petri 行列式在 \\(s=0\\) 有一阶零点。根据 \\(\chi'\_{18}\\) 在超椭圆除子上具有二阶零点的定理，

\\[ \\|\chi'\_{18}(C_N)\\|\_{\mathrm{Hdg},\infty} =cN^{-2}(1+o(1)), \qquad c>0. \\]

这里极限曲线是光滑的，所以 Hodge 度量本身连续、非退化。于是

\\[ -\log\\|\chi'\_{18}(C_N)\\|\_{\infty} =2\log N+O(1). \\]

素数 \\(2\\) 贡献。 若上述紧致模型范数引理成立，则

\\[ \operatorname{ord}\_2(\chi'\_{18})\log2=O(1). \\]

三者相加：

\\[ 18h_F(C_N) =(52+2)\log N+O(1), \\]

所以

\\[ \boxed{ h_F(C_N)=3\log N+O(1). } \\]

这是一个重要简化：我们不再需要单独证明平面留数 Gram 行列式与稳定积分 Hodge 格之间的全局比较，才能得到高度的主项。 一个规范化的积分模形式已经同时编码了这些变化。

最后使用经典算术 Noether 公式。由于复曲线在 \\(N\to\infty\\) 时趋向光滑超椭圆曲线，Faltings delta 保持有界，因此

\\[ W(C_N)=12h_F(C_N)-D(C_N)+O(1) =10\log N+O(1). \\]

得到

\\[ \boxed{ W(C_N)-3D(C_N) =-68\log N+O(1). } \\]

这条推导使用的所有全局恒等式都有经典文献依据；尚需正式关闭的是素数 \\(2\\) 处模空间模型范数的连续性与局部阶数识别。

因此，目前可以把数学依赖关系压缩为：

\\[ \boxed{ \begin{gathered} \text{真实奇素数稳定约化} \\\ +\quad \text{de Jong 的积分模形式恒等式} \\\ +\quad \text{一个紧致 }2\text{-adic 模型范数引理} \\\ +\quad \text{经典算术 Noether} \\\\[2pt] \Downarrow \\\\[2pt] W(C_N)-3D(C_N)=-68\log N+O(1). \end{gathered} } \\]

## 4. 为什么不能只引用“稳定约化类型局部常数”？

这里发现了上一轮论证中一个需要纠正的逻辑点。

Schrettner 的定理确实说明，定义方程充分 \\(p\\)-adically 接近时，可以找到特殊纤维相同的正则模型。该定理已发表于 Quarterly Journal of Mathematics。

[image](https://www.google.com/s2/favicons?domain=https://academic.oup.com\&sz=32)

Oxford Academic



但是：

\\[ \text{相同的特殊纤维} \quad\not\Longrightarrow\quad \text{相同或有界的 Horikawa 指数}. \\]

事实上，我们此前研究过的加权模型已经给出一个反例。

固定 \\(p\ge5\\)，考虑

\\[ XZ-Y^2=p^kW,\qquad W^2=X^4+Y^4+Z^4. \\]

这些模型的特殊纤维都是同一条光滑超椭圆曲线，稳定节点贡献始终为零：

\\[ \delta_p=0. \\]

但其积分 Petri 映射的余核为

\\[ \operatorname{coker}\mu\simeq\mathbb Z_p/(p^k), \\]

因此

\\[ \boxed{\operatorname{Ind}\_p=k\longrightarrow\infty.} \\]

GitHub 的 [Iteration XXVIII](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/GENUS3_ITERATION28_2026-10-08.md) 已经验证了对应的模论余核定理；加权曲线的特殊纤维光滑性则可由八次分支多项式的无重根性直接检查。

这个例子说明我们必须控制的是模形式到其零除子的 \\(p\\)-adic 接近程度，而不能只控制特殊纤维的组合类型。

为什么原来的 \\(N\equiv3\pmod{24}\\) 族没有同样的问题？

因为它的参数被限制在

\\[ U=3+8\mathbb Z_2, \\]

而整个 \\(U\\) 都避开了使泛纤维奇异或超椭圆的参数。相应的 \\(\chi'\_{18}\\) 在这个紧集上处处不为零。

在前面的 \\(s=p^k\\) 例子中，参数却趋于 \\(s=0\\)，而 \\(s=0\\) 正是一个光滑超椭圆泛纤维；模形式在那里为零，故不可能得到一致的正下界。

这一区别是本轮证明中最重要的非阿基米德现象。 它解释了为什么某些有相同良好约化的曲线可以具有任意大的 Petri 指数，同时又不妨碍我们在远离超椭圆除子的紧参数集上获得有界性。

## 5. 一项独立的 \\(2\\)-adic 参数计算

令 \\(u=3+8a\\)，其中 \\(a\in\mathbb Z_2\\)。则

\\[ u^2=9+16(3a+4a^2). \\]

映射

\\[ a\longmapsto 3a+4a^2 \\]

是 \\(\mathbb Z_2\\) 的双射：其导数 \\(3+8a\\) 恒为奇数，而模 \\(2\\) 时该映射就是恒等映射，故可逐级应用 Hensel 引理。

因此

\\[ \boxed{ \\{u^2:u\in3+8\mathbb Z_2\\} =9+16\mathbb Z_2. } \\]

这允许我们直接在 \\(n\\)-参数上研究整个紧圆盘。

GitHub 已给出的原始平面判别式候选表达式是

\\[ \operatorname{Disc}(F_n) = 2^{28}(n-2)^6(n-1)(3n-2)^4(n+2)^2. \\]

按照其指定的 primitive normalization，对所有 \\(n\in9+16\mathbb Z_2\\)：

\\[ v_2(n-1)=3, \\]

而其余三个因子都是奇数。因此

\\[ \boxed{v_2(\operatorname{Disc}(F_n))=31.} \\]

注意：31 是平面模型判别式的阶，不是稳定节点厚度。 我们不能直接把它当作 \\(D_2\\)，也不能未经证明便把它分配成 Hodge 格指数与 Horikawa 长度。

但这一计算进一步确认：我们研究的是一个固定的、远离特征零奇异参数的紧致 \\(2\\)-adic 圆盘。

## 6. 本轮得到的数学结论与尚存的证明责任

| 事项                         | 现在的判断                                 |
| -------------------------- | ------------------------------------- |
| 奇素数稳定模型及节点厚度               | 有直接代数几何证明路线，关键局部条件已复核                 |
| 奇素数 Horikawa 指数            | 为零，由稳定平面四次曲线的积分 Petri 同构推出            |
| 无穷处 \\(\chi'\_{18}\\) 范数   | \\(cN^{-2}(1+o(1))\\)，来自光滑超椭圆极限与二阶消失  |
| 素数 2 的节点及 Horikawa 有界性     | 已归结为一个模形式模型范数的紧致性引理                   |
| \\(h_F=3\log N+O(1)\\)     | 可由 de Jong 模形式恒等式直接推出，仍须完成该局部引理的严格实例化 |
| \\(W-3D=-68\log N+O(1)\\)  | 随后由经典算术 Noether 推出                    |
| 一般 genus-three Parshin 不等式 | 仍未证明                                  |

我认为现在可以把最有价值的下一项工作表述得十分精确。

### 下一项独立数学任务

对

\\[ U=3+8\mathbb Z_2 \\]

上的曲线族 \\(u\mapsto C_u\\)，构造 \\(\lambda^{18}\\) 的稳定模型范数，并证明：

\\[ \boxed{ \inf\_{u\in U} \\|\chi'\_{18}(C_u)\\|\_{2,\mathrm{model}}>0. } \tag{\*} \\]

完整证明应包含：

- 从光滑曲线族到 \\(\mathcal M_3^{\mathrm{an}}\\) 的连续映射；
- 在稳定曲线堆栈上由积分 Hodge 线丛诱导的模型度量；
- 必要有限扩域后的局部阶数与模型范数的对应，以及除以分歧指数的规范；
- 对 \\(\chi'\_{18}\\) 的非消失性应用紧致性。

Schrettner 的局部约化定理可以辅助构造稳定模型，但不能替代最后两项。

一旦 (\*) 被严格实例化，前面通过 \\(52+2=54\\) 得到 Hodge 高度主项的证明链就能够关闭。 然后调用经典算术 Noether，便可完成这个具体无限族的 \\(-68\\) 渐近式。

## 7. 最终研究判断

这轮最大的推进不是又计算出一个系数，而是把此前分散的困难统一起来：

\\[ \boxed{ \text{一份积分模形式 }\chi'\_{18} \quad\Longrightarrow\quad \text{有限处 Horikawa 与节点贡献} +\text{无穷处 Hodge 高度}. } \\]

因此我建议下一轮只攻 (\*)，而不是再次研究 epsilon 超可加性、完整 Quillen torsion 或更多稳定图分类。

与此同时，必须保持对一般 Parshin 目标的清醒判断。我们这个特殊族的有限处 Horikawa 指数几乎处处为零，节点边界却以 \\(26\log N\\) 增长，所以它天然产生很强的负缺陷。它是一个优良的端到端验证对象，却不能自动揭示一般情况下如何控制巨大的有限处 Horikawa 指数。

对于一般 genus-three 曲线，真正困难的仍是有限处超椭圆接近度与无穷处模形式范数之间的全局单侧关系。

我认为目前应将两件事分开：先完成这个有望成立的无限族定理；然后把全局 adelic 机制作为另一项独立研究，而不是让后者继续阻塞前者。