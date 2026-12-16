# Minimum sums at each index sum

Let $A$ and $D$ be arbitrary finite arrays of signed binary integers, indexed from zero, with lengths $l$ and $r$. Put $L=l+r$. Use sign and magnitude, allowing leading zeros. A zero or empty magnitude represents zero with either sign.

## Required output

If either array is empty, the output is empty. Otherwise, for each $k$ from $0$ through $L-2$ in order, consider all ordered pairs $(i,j)$ with $0\le i<l$, $0\le j<r$ and $i+j=k$. Return one binary record containing

- the exact minimum $m_k$ of $A_i+D_j$ over these pairs,
- any one pair of original indices attaining $m_k$, and
- the exact number of pairs attaining $m_k$.

Distinct positions count separately even when their entries agree.

## Computation model

Ordinary memory holds binary data and supports random access. Charge input, initialization, addressing, control, arithmetic, reads, writes and output by bit length, including every word of multiword operations. Ordinary arithmetic on $v$-bit operands, including multiplication and Euclidean division, can use $O((v+1)^2)$ bit steps.

The machine also has unbounded integer registers, initially supplied only with the constant one. The only operations on these registers are exact addition, subtraction and comparison. Each costs one step plus ordinary addressing costs. A comparison returns a Boolean. There is no register bit access, shift, multiplication, division, rounding, remainder or conversion to a word or address. This model goes beyond a short-word Word RAM. All inputs and register contents are integers.

## Question

Let $M$ be the maximum of one and all supplied magnitude lengths. Let $\mathrm{bits}(L)$ be the binary length of $L$, with $\mathrm{bits}(0)=1$, and set $B=M+\mathrm{bits}(L)+6$.

Is there a uniform deterministic algorithm that produces all the records on every input in worst-case time $O((L+1)^{2-\varepsilon} B^c)$ for some fixed $\varepsilon>0$ and $c\ge 0$? The exponent saving must hold uniformly over all input precisions.
