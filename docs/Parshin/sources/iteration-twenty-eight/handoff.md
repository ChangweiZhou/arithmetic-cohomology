## GitHub 同步结果

截至本次检查，`arithmetic-cohomology` 的两个活跃分支为：

| 分支                           | 最新提交                                                                                                               | 核实的进展                                       |
| ---------------------------- | ------------------------------------------------------------------------------------------------------------------ | ------------------------------------------- |
| `main`                       | [`5e7e4aa`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/5e7e4aae7eaf459bb42211bf58041724b2f3a4ae) | 原始全局 Dolbeault 算子的弱 \\(H^1\\) 已证明有限维，并有调和代表 |
| `codex/parshin-ramification` | [`d30f3f7`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/d30f3f7c059d099016a1fe720c4faa8f86a64f21) | 第 XXIV–XXVI 轮图论结果已形式化，新增全局截面高度反模型           |
| 已合并的 Mumford 工作              | [`b09ae0b`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/b09ae0bbf410)                             | 建立了从实际整数幂次比较推出数值 Noether 等式的 Lean 桥梁        |

这些确实是形式化进展，但它们解决的是不同层次的问题。

`main` 上的解析进展尤其值得肯定：不再只是抽象有限维 Hermitian 复形，而是在实际积分 \\(\bar\partial\\) 算子上证明了闭值域、紧性、有限维 \\(H^0/H^1\\) 和调和表示。仍缺弱解正则性、完整代数—解析上同调同构、谱 zeta 和 Quillen 范数。

另一方面，新 Mumford 桥梁的精确形式是：只要已经有一个实际的整数幂次比较及其范数修正，就能推出数值 Noether 公式；不必先抽取积分十二次根。 但这些真正的几何比较映射及其 Quillen 异常仍然没有构造完成。

至于 Parshin，最新第 XXVI 轮反而给出了两个重要的否定性结果：

- Zhang \\(\epsilon\\) 超可加性已有已发表的 height-jump 理论可推导，不是我们发现的新的 BMY 正性机制；沿比例长度方向，所谓严格节省必然为零。
- 即使存在一组没有共同零点的整数模形式，并且每个无穷处都可以选出范数不小的截面，也不能由此控制全局算术高度：不同 places 所选择的截面可能完全不一致。

所以，现阶段还没有出现使 Parshin 原猜想更接近证明的新的单侧高度不等式。不过第二个否定结果告诉我们下一步究竟必须研究什么。

## 本轮新结论：仅靠稳定图，原则上无法控制 genus 3 的全部算术缺陷

这次可以从现有 Lean 结果中提取一个比继续研究 \\(\epsilon\_\Gamma\\) 更有针对性的判断。

即使曲线在某个素数处具有完全良好的约化，节点判别式和所有稳定图不变量都为零，整数 Petri 映射的余核仍然可以任意大。

这不是抽象格论反例，而可以用我们仓库已有的 double-conic 模型直接实现。

### 1. 一族真正的 genus 3 算术曲线

固定一个奇素数 \\(p\\)，令

\\[ R=\mathbb Z_p,\qquad s=p^N,\qquad N\ge1. \\]

考虑加权射影空间 \\(\mathbb P_R(1,1,1,2)\\) 中的曲线

\\[ \boxed{ \begin{cases} XZ-Y^2=sW,\\\ W^2=X^4+Z^4, \end{cases} } \tag{1} \\]

其中 \\(X,Y,Z\\) 的权重为 1，\\(W\\) 的权重为 2。

模 \\(p\\) 约化后，第一条方程成为

\\[ XZ=Y^2. \\]

参数化这条光滑圆锥曲线：

\\[ X=u^2,\qquad Y=uv,\qquad Z=v^2. \\]

第二条方程变成

\\[ W^2=u^8+v^8. \\]

当 \\(p\ne2\\) 时，二元八次式 \\(u^8+v^8\\) 没有重根，因为在仿射坐标下，其导数为 \\(8u^7\\)，不可能与 \\(u^8+1\\) 同时为零。

因此特殊纤维是一条光滑的超椭圆 genus 3 曲线。利用该加权完全交的平坦性及光滑性判别，得到一个在 \\(p\\) 处具有良好约化的模型。

所以

\\[ \boxed{ D_p=0,\qquad \Gamma_p=\\{\text{单个 genus 3 顶点}\\},\qquad \epsilon\_{\Gamma_p}=0. } \tag{2} \\]

没有任何节点，也没有图循环。

### 2. 但是整数 Petri 指数可以任意大

由加权伴随公式，

\\[ \omega\_{\mathcal C/R}\simeq\mathcal O\_{\mathcal C}(1). \\]

典范微分的三个基本生成元为 \\(X,Y,Z\\)。二次典范空间具有六个积分基向量，可取

\\[ X^2,\ XY,\ Y^2,\ YZ,\ Z^2,\ W. \\]

考虑实际乘法映射

\\[ \mu:\operatorname{Sym}^2f\_\*\omega \longrightarrow f\_\*\omega^2. \\]

其关系

\\[ XZ=Y^2+sW \\]

表明，在上述积分基中，这个映射的 Smith 标准型为

\\[ \operatorname{diag}(1,1,1,1,1,s). \\]

因此

\\[ \boxed{ \operatorname{coker}\mu\simeq R/(p^N), \qquad \operatorname{length}\_R(\operatorname{coker}\mu)=N. } \tag{3} \\]

这正是 [WeightedPetri.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/RequestProject/Parshin/IterationTwentyOne/WeightedPetri.lean) 中已证明的矩阵行列式 \\(\det\mu=-s\\) 所对应的几何结论。

需要准确区分验证范围：Lean 已证明加权二次商模、积分坐标及矩阵行列式；上面将其识别为真实相对典范层上同调、并证明加权曲线光滑平坦，使用的是这里给出的几何论证，尚不是仓库已完成的端到端 Lean 定理。

将 (2) 和 (3) 放在一起：

\\[ \boxed{ \begin{aligned} D_p&=0,\\\ \epsilon\_{\Gamma_p}&=0,\\\ \log|\Phi_p|&=0,\\\ \operatorname{length}(\operatorname{coker}\mu)&=N\longrightarrow\infty. \end{aligned}} \tag{4} \\]

这给出了一个严格的局部停止判据：任何试图只通过节点厚度、电阻网络、Néron 分支群或 Zhang \\(\epsilon\\) 来控制全部整数 Petri 缺陷的方法，都不可能成立。

它不是 Parshin 原猜想的反例。因为我们尚未控制这条数域曲线在其他有限处和无穷处的贡献；原猜想要求的是全局不等式，而不是逐素数的不等式。

### 3. 它还解释了以前看似矛盾的判别式计算

消去 \\(W\\)，一般纤维的平面四次方程为

\\[ F_s=(XZ-Y^2)^2-s^2(X^4+Z^4)=0. \\]

仓库的 Horikawa 计算给出归一化平面判别式

\\[ \operatorname{Disc}(F_s) =2^{36}s^{28}(1-4s^4)^2. \\]

取 \\(s=p^N\\)，得到

\\[ v_p(\operatorname{Disc}(F_s))=28N, \\]

可是曲线在 \\(p\\) 处实际上具有良好约化。

按照此前的模型缺陷比较，数值分解为

\\[ \boxed{28N=9(3N)+N.} \\]

其中 \\(3N\\) 是相应平面与稳定典范格的预期比较指数，\\(N\\) 则由上面的真实 Petri 余核给出。完整的模型格同一性仍须在几何实现中证明，不能仅由数值相等推出。

因此，以前大量模型判别式增长的现象，现在有了清楚的结构解释：增长可以完全来自积分坐标和光滑超椭圆特殊纤维，而非奇异节点。

## 这对 Parshin 路线的含义

Genus 3 有两个必须同时处理、但本质不同的缺陷来源：

| 来源                  | 几何位置                                   | 现有工具                                          |
| ------------------- | -------------------------------------- | --------------------------------------------- |
| 稳定节点与多尺度退化          | \\(\partial\overline{\mathcal M}\_3\\) | 五个极大稳定图、生成树多项式、电阻、Faltings 渐近                 |
| 光滑超椭圆特化与整数 Petri 退化 | \\(\mathcal H_3\subset\mathcal M_3\\)  | Horikawa 指数、Petri 行列式、\\(\chi'\_{18}\\)、积分典范格 |

前者已经得到了相当统一的图论描述。后者却可以在前者完全为零时任意增长。

这说明我们此前试图仅通过图论的统一正性来完成 BMY，从研究方向上就缺少了必要的一部分。

而把两者合并之后，已有的精确公式仍只是

\\[ 18\widehat{\deg}\lambda =2I+2D-S\_\infty, \\]

其中 \\(S\_\infty=\sum\_\sigma\log\\|\chi'\_{18}(C\_\sigma)\\|\\)，并须采用匹配的归一化。它能够准确记账，但本身没有给出所需的不等式方向。

结合 Noether，我们得到

\\[ W=\frac13D+\frac43I-\frac23S\_\infty -\delta\_\infty+12[K:\mathbb Q]\log(2\pi). \\]

这再次显示：真正需要控制的是有限处 Petri 缺陷与无穷处模形式范数的全局相关性，而不是再证明一个独立的图论正性定理。

## 下一步判断

这次迭代没有证明新的 BMY 上界，但得到一个足够具体的研究筛选结论：

1. 结束将 \\(\epsilon\\) 超可加性作为主线的研究。该性质已有几何来源，而且不能提供普遍严格节省。
2. 将上面的良好约化／高 Petri 指数族保留为固定回归测试。任何新提出的“节点控制所有误差”定理都必须通过它。
3. 把主要证明资源转向一个真正的全局、带符号的算术高度比较。它必须同时保留 Petri 内部除子、无穷处范数和不同素数之间的积公式关联，并且不能把 Parshin 上界作为假设。

现有 DRR、Mumford 和 Dolbeault 形式化使这个目标的几何对象越来越明确，但还没有提供那条单侧不等式。

本轮的结论比“又多了一个例子”强：我们证明了为什么此前统一所有稳定退化图仍不足以触及 genus-3 Parshin 的核心，并明确识别了稳定边界之外的第二种独立退化机制。

这也意味着下一轮不能再泛泛地推进图论或上同调基础设施；必须尝试证明一个能够约束这种全局 Petri／Hodge 相关性的具体不等式。