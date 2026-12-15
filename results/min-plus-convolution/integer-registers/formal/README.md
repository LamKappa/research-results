# Lean proofs for Integer Min-Plus Convolution with Unbounded Integer Registers

**AI research candidate · Evidence v3 for the v1 paper.** Both bounds use Model A. Each wide addition, subtraction and comparison has unit cost. No corresponding short-word Word RAM bound is claimed. The [verification record](../verification.md) gives the tested bytes and review scope.

| Start here | What the theorem says |
| --- | --- |
| [MinPlus.TheoremA](Evidence/TheoremA.lean#L81) | The controller with the progression-free product returns every requested record with the explicit exponential remainder. |
| [MinPlus.TheoremB](Evidence/TheoremB.lean#L16) | The controller with the lifted product has the same output and a fixed polynomial precision factor. |
| [MinPlus.Signed.Solved](Signed.lean) | Number of rows, feasibility, value, original indices, optimality over all pairs and the size of the entire set of minimizing left indices. |
| [MinPlus.Control.run](Evidence/Control.lean#L14) | Both data and charges are projections of one fixed execution on the two supplied sequences. |

Each input word has a Boolean sign and a list of magnitude bits, least significant first. A true sign bit denotes a negative sign. Magnitudes may be empty, zero or padded. The first two theorems have no further input arguments. Values and tie counts are exact. Given the output index, each eligible left index determines its unique right partner.

## Reproduction

Use a new copy of this directory and the SDK pinned by [lean-toolchain](lean-toolchain). The tested SDK is Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Lake 5.0.0-src+eb6cafb. The [package definition](lakefile.toml) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Preserve all nine revisions in [the manifest](lake-manifest.json). Pre-provision the matching Git checkouts at `.lake/packages/<name>` for an offline run, or allow Lake to fetch missing external packages. No parent project or externally supplied search path is needed.

```sh
set -eu
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_HOME
export LEAN_NUM_THREADS=1 LAKE_NO_CACHE=1 MATHLIB_NO_CACHE_ON_UPDATE=1
shasum -a 256 -c SHA256SUMS.txt
lake --no-cache --wfail build Evidence
lake env lean MinPlus.lean
lake env lean Evidence.lean
for name in RealT4 Diagonal Merge Signed Bridge IntegerAP IntegerPrice MinPlus Evidence
do
  lake env leanchecker -v "$name"
done
shasum -a 256 -c SHA256SUMS.txt
```

On Linux, `sha256sum -c` can replace `shasum -a 256 -c`. Expect 131 checksums for the 128 Lean sources and three build inputs. The [original entry](MinPlus.lean) prints ten axiom reports. The [extended entry](Evidence.lean) adds forty. Rechecking either entry alone loads the built imports. The loop replays every project module once with the kernel. Use the SDK binaries on the executable search path.

## How the rates are stated

Let $L$ be total input length and $B$ the largest supplied magnitude length, increased to at least one, plus $\mathrm{bits}(L)+6$. This is [Wire.B](MinPlus/Binary.lean). Put $e(L)=\lfloor\sqrt{\lfloor\log_2(L+2)\rfloor}\rfloor$. For nonnegative integers, [Rate.threeHalves](Evidence/Rate.lean) expresses the bound without rounding a real root. It means $T^2\le (L+1)^3 F^2$ for the actual charge $T$. The factors are

- A uses $F=8\cdot 2^{30e(L)}\cdot 10^{21}(B+10)^6$.
- B uses $F=8(10^{20}+3^{53})(B+20)^{58}$.

These conservative exponents and constants certify the two growth statements. [Rate.nlog, root_bound, overhead and transferA](Evidence/Rate.lean) bound the first remainder using only $L$. [Control.solve](Evidence/ControlBound.lean#L42) separates the controller from the number of product invocations. The conditional interface [Charged.lifted](Evidence/TheoremA.lean#L62) is instantiated by [lifted_contract](Evidence/TheoremB.lean#L11). No hypothesized product appears in either final theorem.

## Reading the algorithms

**Controller.** [ControlScan](Evidence/ControlScan.lean) scans sign bits, digits and delimiters before the program knows the input widths. [ControlInput](Evidence/ControlInput.lean) charges raw addresses even for redundant zeros, normalizes the inputs, translates the signs and materializes the caches. [PrimeWord](Evidence/PrimeWord.lean) implements ordinary arithmetic on bit lists. [ControlWord](Evidence/ControlWord.lean) handles scalar gates and guarded digit operations. [ControlRecords](Evidence/ControlRecords.lean) builds each request and both record types from scalar expressions. [ControlBatch](Evidence/ControlBatch.lean) visits the rectangles and charges readout. [ControlLoop](Evidence/ControlLoop.lean) performs four tests and the entire descent at each precision. The last product drops the bit tests. [ControlMerge](Evidence/ControlMerge.lean) visits all blocks twice. [ControlOutput](Evidence/ControlOutput.lean) writes the signed value and the three unsigned fields.

**Theorem A.** [Prescribed](Evidence/Prescribed.lean) gives the list-size bound for arbitrary legal single-bucket records and requests. [IntegerAP](IntegerAP.lean) loads the heap, executes the pointer program and visits the output. Its wide cells contain integers. The embedding into the additive real semantics is a proof map. No real constant is read at run time. See [the upstream physical program](RealT4/PhysicalAP.lean) and the [attribution](../LICENSE.md).

**Theorem B.** Read [OnePrime](Evidence/OnePrime.lean) first. Each requested row determines the left block. Only $N$ possible output indices remain. With $n=Nb$ requests, an occupied band of width $D$ therefore satisfies $D\le N$, and its row capacity $\lfloor n/D\rfloor$ is at least the block length $b$. A prime larger than that capacity is already larger than any answer. Even empty bands are charged. This argument is specific to the convolution calls.

1. [Dispatch](Evidence/Dispatch.lean) labels repeated requests using the suffix trie program and constructs one shared page for each band. [PrimeSetup](Evidence/PrimeSetup.lean) uses a bounded sieve, factor scan and generator search. Existence results prove those scans succeed. The data are computed by the scans.
2. [FastCost](Evidence/FastCost.lean) constructs recursive ordinary products and proves size and depth. [FastLevel](Evidence/FastLevel.lean) uses cyclic vectors of twice the transform length and subtracts opposite halves. [FastChirp](Evidence/FastChirp.lean) gives the field and integer transforms. [FastRun](Evidence/FastRun.lean) executes the finite network on indexed banks. [FastGeneration](Evidence/FastGeneration.lean) counts construction events, copies, selectors and charged additions. [FastAddress](Evidence/FastAddress.lean) bounds the bank and exponent widths.
3. [Pass](Evidence/Pass.lean) runs the first transforms, the sparse folds, the second lift, the descending accumulator, comparison decoding and the short transforms. [Meter](Evidence/Meter.lean) counts the actual wide loops. [ChargeProof](Evidence/ChargeProof.lean) connects the cost of every vector call to the fixed tariff and covers short inversions with [PrimeInverse](Evidence/PrimeInverse.lean).
4. [Packing](Evidence/Packing.lean), [Orthogonal](Evidence/Orthogonal.lean) and [Recover](Evidence/Recover.lean) justify the expansion and extraction. The lift uses distinct row and column polynomials. Expanded matrices, triples and coefficients in these specifications are proof objects. [Readout](Evidence/Readout.lean) returns actual values. [AllPages](Evidence/AllPages.lean) closes the product contract with charge at most $n(u+10)^{53}$ for the ordinary field-width parameter $u$.

The cost model is the charged abstract program described in the [verification record](../verification.md). Mathematical functions representing memory or a whole circuit layer have explicit storage and scheduling conventions. The SDK checks proofs. The release does not include a native compiler or a machine-speed benchmark.
