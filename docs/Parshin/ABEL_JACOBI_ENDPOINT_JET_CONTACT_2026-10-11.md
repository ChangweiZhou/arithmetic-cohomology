# 研究结果：Abel–Jacobi endpoint jet 能否突破 hyperelliptic contact 障碍？

我核对了 [Parshin 分支](https://github.com/ChangweiZhou/arithmetic-cohomology/tree/codex/parshin-branch) 的 Petri normal form、Wronskian boundary 和 arithmetic jet 研究记录，并进一步计算了端点 jet 的三阶项。

目前得到一个比原先判断更明确的结论：

二阶 Abel–Jacobi endpoint jet 与 separating boundary 上的 residual Petri section，确实是同一个 Wronskian 机制的两种表示。三阶 jet 则提供了一个在 Weierstrass 点仍然非退化的量，但这种额外非退化性本身仍不能限制任意高阶 Petri contact。

这里还有一个重要区别：边界上的比较可以精确写出；离开边界后的比较却存在延拓不唯一性。这恰好决定了新机制能否提供独立信息。

## 一、首先完成要求的比较：二阶端点 jet 与 residual Petri section

设 \\(M\\) 是 genus 2 曲线，\\(P\in M\\)，选择局部坐标 \\(u(P)=0\\)，以及典范微分

\\[ \omega_1=f(u)\\,du,\qquad \omega_2=g(u)\\,du. \\]

令

\\[ A(u)= \begin{pmatrix} \int_0^u f(t)\\,dt\\\ \int_0^u g(t)\\,dt \end{pmatrix}, \qquad D(u,v)=\det(A(u),A(v)). \\]

直接展开得到

\\[ D(u,v) = \frac{uv(v-u)}2 \bigl(f(0)g'(0)-g(0)f'(0)\bigr) +O\_{\mathrm{tot}}(4). \\]

因此，归一化端点外积

\\[ \mathcal J(P) := \left. \frac{2D(u,v)}{uv(v-u)} \right|\_{u=v=0} \\]

满足精确恒等式

\\[ \boxed{\mathcal J(P)=\operatorname{Wr}\_P(\omega_1,\omega_2).} \tag{1} \\]

这里的商在形式幂级数环中可消去；等式按选择的局部坐标和 Hodge 框架书写。更内在地，它就是 first-jet evaluation map 的行列式：

\\[ \det\left( H^0(M,K_M)\longrightarrow J^1_P(K_M) \right). \\]

于是 \\(\mathcal J\\) 并非仅仅与 Wronskian 有相同零点，而是给出了同一个截面：

\\[ \mathcal J\in (P^\*K_M)^{\otimes3} \otimes\det H^0(M,K_M)^{-1}. \\]

### 与 Petri 的直接矩阵比较

在 separating boundary \\(D_1=(s=0)\\) 上，已有 Petri 计算中的两个混合截面除以 \\(s\\) 后，产生主部矩阵

\\[ B= \begin{pmatrix} a_0f(0)&a_0g(0)\\\ a_0f'(0)+a_1f(0)& a_0g'(0)+a_1g(0) \end{pmatrix}. \\]

它具有明确的分解：

\\[ B= \underbrace{ \begin{pmatrix} a_0&0\\\ a_1&a_0 \end{pmatrix}}\_{\text{可逆}} \underbrace{ \begin{pmatrix} f(0)&g(0)\\\ f'(0)&g'(0) \end{pmatrix}}\_{\text{Abel--Jacobi jet}}. \\]

因此

\\[ \det B=a_0^2\mathcal J(P). \\]

结合原 Petri 矩阵的可逆 \\(4\times4\\) 部分，在现有 principal-parts 几何识别成立的前提下，可得

\\[ \boxed{ \left.\frac{\det\nu}{s^2}\right|\_{D_1} =\varepsilon\\,\mathcal J(P), \qquad \varepsilon\in\mathcal O\_{D_1}^{\times}. } \tag{2} \\]

这是所要求的相对截面比较在边界上的局部形式。其不同的线丛框架和节点平滑因子由可逆因子吸收。

第一个问题由此可以判定：在 separating boundary 上，二阶端点外积没有产生独立于 residual Petri section 的新消失条件。

这也与仓库已有的 [Petri arithmetic jet bridge](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-branch/docs/Parshin/PETRI_ARITHMETIC_JET_BRIDGE_2026-10-10.md) 一致。该文件还明确指出，实际 genus 3 相对双典范层的几何识别尚未完成 Lean 认证，因此不能把上述边界比较误报为已完成的形式化定理。

## 二、三阶端点 jet 确实包含新的非退化信息

接下来把计算推进一阶。

记

\\[ a=A'(0),\qquad b=A''(0),\qquad c=A'''(0). \\]

对端点外积展开到总次数四：

\\[ \boxed{ \begin{aligned} D(u,v) ={}&\frac12\operatorname{Wr}(P)\\,uv(v-u)\\\ &+\frac16\operatorname{Wr}'(P)\\, uv(v^2-u^2)\\\ &+O\_{\mathrm{tot}}(5). \end{aligned}} \tag{3} \\]

因为

\\[ \operatorname{Wr}'(P) =\det(a,c), \\]

所以第二个系数来自 Abel–Jacobi 映射的三阶导数。

在 Weierstrass 点，genus 2 Wronskian 具有简单零点，因而

\\[ \operatorname{Wr}(P)=0,\qquad \operatorname{Wr}'(P)\ne0. \\]

注意第二个导数的坐标表达依赖局部参数，但在 Wronskian 零点，其非零性是内在的。

于是：

\\[ \boxed{ D(u,v)= \frac{\operatorname{Wr}'(P)}6 uv(v-u)(v+u)+O\_{\mathrm{tot}}(5). } \tag{4} \\]

这里出现一个真正有意义的现象。

二阶端点非退化性在 Weierstrass 点失效，但三阶端点非退化性立即恢复。

它意味着端点映射具有有限阶的 osculating nondegeneracy。换成 jet evaluation 的语言，就是一阶 jet evaluation 降秩，但二阶 jet evaluation 仍保持满秩。

然而，这还不是接触深度的控制。下面可以用仓库中的实际 arithmetic genus 2 示例进行更严格的测试。

## 三、一个显式反例：二阶接触任意深，三阶 jet 始终是单位

取仓库已有的 genus 2 算术族

\\[ M_m:\quad y^2=x(x-1)(x-2)(x-3)(x-4)+5^{2m}, \\]

并取

\\[ P_m=(0,5^m). \\]

设 \\(r=5^m\\)，并把 \\(y-r\\) 作为 \\(P_m\\) 附近的局部参数。

选择

\\[ \omega_1=\frac{dx}{y}, \qquad \omega_2=\frac{x\\,dx}{y}. \\]

由隐函数微分，

\\[ \frac{dx}{dy}=\frac{2y}{F'(x)}. \\]

因此 Wronskian 的局部系数为

\\[ W(y)=\frac{8y}{F'(x(y))^3}. \\]

因为

\\[ F'(0)=24,\qquad F''(0)=-100, \\]

可以直接算出

\\[ \boxed{W(P_m)=\frac{5^m}{1728}} \tag{5} \\]

以及

\\[ \boxed{ W'(P_m)= \frac{24+25\cdot5^{2m}}{41472}. } \tag{6} \\]

两个分母都是 \\(5\\)-进单位，而式 (6) 的分子模 \\(5\\) 等于 \\(4\\)。

所以：

\\[ \boxed{ v_5(W(P_m))=m,\qquad v_5(W'(P_m))=0. } \tag{7} \\]

将它代入端点外积的二阶、三阶系数：

\\[ \begin{aligned} J_2(P_m)&=\frac{5^m}{3456},\\\ J_3(P_m)&= \frac{24+25\cdot5^{2m}}{248832}. \end{aligned} \\]

得到

\\[ \boxed{ v_5(J_2)=m,\qquad v_5(J_3)=0 \quad\text{对所有 }m\ge1. } \tag{8} \\]

这是本轮进一步计算得到的一个明确结果。

它说明什么？

二阶端点系数 J₂三阶端点系数 J₃

036912345678

沿显式 genus 2 算术族计算的 5-adic 消失阶数；三阶系数始终为单位

这个实例比仅仅观察 \\(t=\pi^N\\) 更有说服力：它同时包含实际的 genus 2 代数曲线、积分典范微分、端点 jet 和无界的 \\(5\\)-进接触。

三阶 jet 非退化完全没有阻止二阶 jet 的任意深消失。

此处的端点积分只需要截至三阶的形式展开；在剩余特征 \\(5\\) 下，涉及的 \\(2\\)、\\(3\\)、\\(6\\) 均可逆。没有假设任意阶 Abel 积分都具有整系数。

这也说明，单纯把端点 jet 的阶数继续提高，并不能自动突破旧障碍。

## 四、离开 separating boundary 后，真正的问题是延拓不唯一

令

\\[ h=\frac{\det\nu}{s^2}. \\]

从第一部分，我们知道边界上的比较：

\\[ h|\_{s=0}=\varepsilon\\,\mathcal J. \\]

因此，对任何选定的边界 Wronskian 坐标 \\(w\\) 的延拓，都可以写成

\\[ \boxed{h(s,w,z)=a(s,w,z)w+s\\,b(s,w,z),} \tag{9} \\]

其中 \\(a\\) 是单位。

看起来 \\(s\\,b\\) 正是要寻找的新增信息。

但是这里存在一个关键问题：\\(b\\) 并不是内在不变量。

例如，考虑

\\[ h=w-s. \\]

作形式坐标变换

\\[ w'=w-s, \\]

则立即得到

\\[ h=w'. \\]

原本看似独立的平滑修正项 \\(-s\\) 完全消失了。

更一般地，仓库 normal form 给出的

\\[ h=\varepsilon(s,w,z)\bigl(w-\phi(s,z)\bigr) \\]

在坐标

\\[ \tau=w-\phi(s,z) \\]

中就是

\\[ h=\varepsilon\tau. \\]

因此，原研究设想中的两种情况——「比较只差单位」与「比较出现非平凡新项」——还需要增加一个条件：

所谓新项必须在改变边界坐标的延拓、Hodge 框架以及平滑参数之后仍具有内在意义。

否则它只是选择不同形式坐标所产生的修正。

这不是否定寻找新信息，而是排除了一个很容易形成伪突破的来源。

### 截断信息的精确边界

现有结果其实已经给出

\\[ (s,h)=(s,w). \\]

沿 DVR 参数弧，设

\\[ n=v\_\pi(s),\qquad e=v\_\pi(h), \\]

则

\\[ \boxed{ \min(e,n)=\min(v\_\pi(w),n). } \tag{10} \\]

如果 \\(e\<n\\)，边界 jet 的确确定了接触阶数。

但如果 \\(e\ge n\\)，端点 jet 对深度 \\(e\\) 不再具有确定能力。

例如

\\[ s=\pi,\qquad w=\pi+\pi^N,\qquad h=w-s=\pi^N. \\]

于是

\\[ v\_\pi(w)=1,\qquad v\_\pi(h)=N. \\]

此处 \\(w\\) 是相对于所选边界重traction的延拓坐标，而非脱离该选择的内在端点不变量。

这正好解释为什么边界比较不能直接升格为所有平滑族上的接触阶数等式。

## 五、还有一个值得提炼的几何机制：hyperelliptic involution 的可延拓性

前面的计算主要给出了限制。我认为还能提炼一个更积极的几何解释。

考虑 separating curve

\\[ C_0=M\cup_P E \\]

其中 \\(P\\) 是 genus 2 的 Weierstrass 点。

由于 \\(P\\) 固定于 \\(M\\) 的 hyperelliptic involution，而椭圆曲线也有以附着点为原点的取负 involution，我们可以在节点两侧选取局部参数，使两个 involution 分别为

\\[ u\longmapsto-u,\qquad v\longmapsto-v. \\]

现在取节点平滑

\\[ uv=s. \\]

由于

\\[ (-u)(-v)=uv=s, \\]

这个平滑方程本身保留了 involution。

在 quotient 上，令 \\(U=u^2,V=v^2\\)，得到

\\[ \boxed{UV=s^2.} \tag{11} \\]

中心纤维的 quotient 是两条有理曲线在一个节点相交；在这种 equivariant plumbing 中，光滑泛纤维的 quotient 仍为 genus 0，因此光滑 genus 3 纤维为 hyperelliptic。

这给出一个构造性的解释：

> Separating Weierstrass contact 测量的，是节点平滑是否能够与两个分支上的 hyperelliptic involution 相容。

如果把 \\(w\\) 选为偏离该 involution-compatible 平滑族的局部方向，那么在这样的形式局部坐标系中，

\\[ h(s,0,z)=0. \\]

又因边界上 Wronskian 具有简单零点，

\\[ \partial_w h(0,0,0)\ne0, \\]

便得到

\\[ \boxed{ h(s,w,z)=w\cdot\text{unit}. } \tag{12} \\]

这比仅有 \\(h\bmod s\\) 的比较更强：在适当选择的 involution-equivariant plumbing 框架里，完整的 residual Petri 参数可以与偏离对合相容性的参数一致到单位倍数。

但需要明确两点。这里说明的是这种形式几何构造所提供的局部机制；要升级为仓库中的实际相对曲线族定理，仍须完成其几何实现及相关 sheaf 比较。其次，所得坐标依赖 equivariant plumbing 的选取，并不是从未标记的平滑族自动获得的规范坐标。

更重要的是，即使接受这个精确形式，

\\[ s=\pi,\qquad w=\pi^N \\]

仍然给出

\\[ \det\nu=\pi^{N+2}\cdot\text{unit}. \\]

因此，能够精确识别接触参数，并不等于能够限制它的阶数。

这也解释了三阶 endpoint jet 为什么没有解决难题：它证明 Weierstrass 接触方向是一个简单的横向方向，却没有禁止算术参数弧以任意高阶贴近相应的 hyperelliptic divisor。

## 六、本轮研究究竟推进到了哪里？

| 研究问题                              | 本轮结果                                   |
| --------------------------------- | -------------------------------------- |
| 二阶 endpoint jet 是否等于 Wronskian？   | 是，给出精确系数比较                             |
| 能否与 separating residual Petri 比较？ | 边界上可以，相差单位                             |
| 三阶 jet 是否包含额外非退化信息？               | 是，在 Weierstrass 点仍非零                   |
| 三阶非退化能否限制深接触？                     | 不能，有显式 \\(5\\)-进反例                     |
| 平滑修正项是否天然独立？                      | 不是，一般依赖延拓坐标                            |
| 能否几何化完整 residual 参数？              | equivariant plumbing 给出一种具体机制，仍需实际几何实现 |
| 任意深 hyperelliptic contact 是否得到解决？ | 没有                                     |

这轮最有价值的结果不是再找到一种检测 Petri 消失的表达式，而是把问题进一步缩小了。

现在可以区分三个层次：

Abel–Jacobi 二阶端点 jet

等于 genus 2 Wronskian

Residual Petri section 在边界上的限制

与端点 jet 相差单位，得到截断接触等式

完整平滑族上的 residual Petri contact

需要控制参数弧与 residual divisor 的相对位置

我的进一步判断是：仅沿着 Abel–Jacobi endpoint jet、Wronskian 和 Petri determinant 这三个对象寻找更多局部导数，突破的可能性已经明显降低。 因为它们的共同横向退化方向现在可以显式识别，而且形式参数弧可以任意深地接近这个方向。

但 involution-compatible smoothing 的构造值得保留。它提供了一个不依赖特殊模形式的几何机制，能够解释 residual Petri 参数究竟测量什么，并有希望在实际相对几何中建立完整比较。

如果继续沿这条路线，真正应检验的就不再是「是否存在另一个非零 jet」，而是 Abel–Jacobi 的平滑延拓能否提供一个不等价于 Petri residual 参数、同时又受族的几何结构约束的内在不变量。

目前这一步没有完成，也没有理由把它伪装成已经解决。但我们已经证明：单靠边界二阶 jet、三阶非退化性和任意选择的平滑修正项，都不能承担这个任务。

## Lean checkpoint (2026-10-11)

The package `RequestProject.Parshin.EndpointJetContact` formalizes the algebraic deductions above. The supplied prose is research source material, not a certificate of geometric hypotheses.

- `Expansion`: exact exterior product of cubic primitive jets, including the total-degree-five remainder; the formal Wronskian derivative; comparison with the existing actual power-series principal-part matrix.
- `Arithmetic`: rational derivative normalization, integral values in `PadicInt 5`, cleared-denominator formulas, exact orders m for W and J2, unit W-prime and J3 of order zero, and arbitrarily deep second-jet contact with unit third jet.
- `Extensions`: boundary ideal equality including unit frame factors; the actual polynomial translation automorphism; exact truncated power-series order equality; fixed smoothing order one with arbitrarily deep corrected contact; and actual formal-series factorization X times a unit from vanishing constant coefficient and unit first coefficient.
- `CompletedNode`: an actual homomorphism R[[U,V]]/(UV-s²) to R[[u,v]]/(uv-s), mapping U,V to u²,v². This is a quotient-ring morphism, not a proof that its image is the entire invariant subring.

Existing `PetriWronskianBoundary` and `PetriContactNormalForm.ContactArcs` supply the principal-part factorization and the actual formal Petri arcs with order 2n+m.

### Remaining geometric obligations

This package does not construct Abel integrals or the proper genus-two curve and canonical sections realizing the finite jets. It does not identify the principal-part matrix with the relative geometric Petri map, prove the determinant-line identity globally, construct an equivariant smoothing/global involution, or identify the full invariant subring or quotient genus. The formal factorization theorem assumes exact vanishing on the transverse divisor; the geometric producer of that hypothesis remains required. Accordingly, unit third-jet detection is not a proof of a thickness inequality.

### Verification

See the focused build and exhaustive declaration/axiom audit recorded in `docs/Integration/ENDPOINT_JET_CONTACT_2026-10-11.json`. No full repository build or geometric closure is claimed.
