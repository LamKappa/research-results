# Checking the offline three-window theorem

**offline-rtsp/three-windows/v1 · AI research candidate**

The source tree contains 598 Lean modules and [three configuration files](../evidence/inputs.txt). It imports Lean and Std from the pinned [Lean 4.35.0 toolchain](lean-toolchain). The [Lake configuration](lakefile.toml) has one target. The [package manifest](lake-manifest.json) has no external packages. There is no dependency on a live checkout of another project.

## From the statement to the program

1. Read [Delivers](Candidate/Offline2087/Final.lean#L10) and [three_windows](Candidate/Offline2087/Final.lean#L74). One fixed machine and polynomials precede the quantifier over inputs. Its unique output gives a full permutation with service starts and a final depot record. The [alternative](Candidate/Offline2087/Final.lean#L77) changes row pricing and the last recovery.
2. Read [the program and expanded rational statement](Candidate/Offline2087/ThreeWindows.lean#L9), [the original action semantics](Candidate/Phys.lean#L14) and [the optimality characterization](Candidate/Optimum.lean#L72). The [real-time comparison](Candidate/Offline2087/RTime.lean#L51) includes real waits. The comparison uses the optimum of the original instance.
3. The [machine](Candidate/Machines.lean#L8), [full input](Candidate/Encoding.lean#L50), [input length comparison](Candidate/Offline2087/Evidence.lean#L13), [row decoder](Candidate/Offline2087/Statement.lean#L43) and [output construction](Candidate/Offline2087/Emit.lean#L146) specify the cost model. The depot has code zero and customer indices are printed starting at one.
4. For the intermediate results see [the table](Candidate/Offline2087/FullCatalogue.lean#L26), [its uniform program](Candidate/Offline2087/LocalCode.lean#L112), [one weighted walk](Candidate/Offline2087/Plain.lean#L56), [the affine search](Candidate/Offline2087/SlopeCertificate.lean#L36) and [its walk](Candidate/Offline2087/SlopeResult.lean#L74). The main schedules use ordinary sample bisection. The [proof map](../verification.md#scope-by-claim) gives the other entry points.

## Rebuild

Use a clean copy of this directory with no build output. With the pinned toolchain already installed, from this directory run

```sh
shasum -a 256 ../evidence/inputs.txt
shasum -a 256 -c ../evidence/inputs.txt
lean --version
lake --version
lake --no-cache --wfail build +Candidate
```

On systems with GNU coreutils the corresponding commands are `sha256sum ../evidence/inputs.txt` and `sha256sum -c ../evidence/inputs.txt`. The portable manifest digest is `84ead77a4f6f56ef1325df16fcf55215c9a46da63d0f0c6e169b7e93a5643de2`. It lists SHA-256, two spaces and the path relative to this directory, sorted by path, with LF line endings. This guide is outside the compiler input set.

[Candidate.lean](Candidate.lean) imports the proof and requests 151 transitive axiom reports. The reference cold build completed 599 jobs including the entry point and Lake bookkeeping. Job counts and message order are secondary to successful elaboration and the [expected root reports](../evidence/roots.tsv). For an additional replay with the same kernel use

```sh
lake env leanchecker --fresh -v Candidate
```

For focused inspection after a successful build, put the following text into a temporary file named `Inspect.lean` outside this tree, and from this directory run `lake env lean "$inspect"` after setting `inspect` to its path.

```lean
import Candidate
#print Offline2087.Delivers
#check Offline2087.three_windows
#print axioms Offline2087.three_windows
#print axioms Offline2087.descendant_variant
#print axioms Offline2087.Blocks.full_table
#print axioms Offline2087.Auxiliary.Plain.D1
```

The indicated roots report only `propext`, `Classical.choice` and `Quot.sound`. The build includes substantial exact arithmetic. See the [run summary](../evidence/checks.json) for observed times and the [verification record](../verification.md) for scope. Building the proofs does not run the enormous enumeration on a routing instance.

## Reused foundations

The public [known-location source tree](https://github.com/LamKappa/research-results/tree/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/formal) and its [source manifest](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/certificates/sources.json) identify the shared files of `online-rtsp/known-locations/v1`. We retain 199 Lean modules byte for byte. These include implementations and proofs for metric data, actions, the offline comparator, static tours, matching, rational optimization and the bit machine. Examples are [physical actions](Candidate/Phys.lean), [the true optimum](Candidate/Optimum.lean#L72) and [the static machine](Candidate/StaticMachine.lean#L124).

The [module inventory](../evidence/shared.tsv) marks 178 shared modules reached from each principal theorem through local declaration types and bodies. The other 21 belong to the imported source closure. Matching a file does not mean that every declaration it contains is used. The toolchain pin and empty package manifest are also identical. This project has its own minimal Lake target and aggregate entry. The shared namespace `OnlineRTSP` reflects that history. For the offline case the program reads the complete release vector. Neither online policy nor a competitive guarantee is required.

[Rights and attribution](../LICENSE.md) · [Paper](../paper.pdf) · [Result](../README.md)
