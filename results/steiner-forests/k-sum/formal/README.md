# Lean guide to K1 and K2

**steiner-forests/k-sum · v3 · AI research candidate**

Start with [KSum.lean](KSum.lean). The theorem `KSum.k1` relates a single run on a binary input to the physical edge bill and the dual encoded in the output. The theorem `KSum.k2` bounds the gap for every feasible instance, including those with LP value zero. **K1's standard bit-time bound is outside this formalization.** The [note](../proof.md) and the [paper, v1](https://github.com/LamKappa/research-results/tree/steiner-forests/paper/v1/results/steiner-forests/paper) give the mathematical arguments.

## Replay

Use a fresh copy of this directory with Elan, Git and the prerequisites for the pinned Mathlib release available. Building ProofWidgets from source can also require Node.js and npm. From this directory on a POSIX shell, run

```sh
LEAN_NUM_THREADS=1 lake --no-cache --wfail build KSum
```

This builds the entire proof. It can fetch and build dependencies on a fresh machine. Allow enough disk space for Mathlib and its build products. [Local measurements and scope](../verification.md) use preinstalled dependencies. The [toolchain](lean-toolchain), [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json) pin Lean 4.35.0, Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and eight transitive packages. The root module prints the axioms of the main declarations. A build checks proofs without enumerating the search on a positive-price instance.

## What to inspect

Names below are relative to `KSum`. The numbering follows the [note](../proof.md).

| Question | Declarations and source |
| --- | --- |
| Which input and output? | [Tape](KSum/Tape.lean) defines `Wire.Instance`, `Wire.wellFormed`, `Wire.machine` and the codecs. [Readback](KSum/Readback.lean) recovers the purchased IDs and recomputes the objective from the rows. Equal partitions contribute with multiplicity. |
| Which forest and LP? | [Network](KSum/Network.lean) and [Physical](KSum/Physical.lean) define undirected reachability, acyclicity and the terminal-component count. [Relaxation](KSum/Relaxation.lean) defines every connected column, its minimum price, the primal and the capped dual. See `partition_labels`, `weak_duality` and `integral_optimum`. |
| How are moves found? | [Trees](KSum/Trees.lean) and [Witness](KSum/Witness.lean) bound the price of a comparison piece and its witnesses. [Exchange](KSum/Exchange.lean) proves `refund_exact`. [Coloring](KSum/Coloring.lean) minimizes raw price via `Table.complete_exact`. [Moves](KSum/Moves.lean) proves `Best.gain`. |
| Why is the dual valid for large columns? | [Truncation](KSum/Truncation.lean) includes `extend_columns`. [LocalSearch](KSum/LocalSearch.lean) derives stopping from a finite iteration budget, proves `Cert.feasible` and `Cert.certificate_cost`, and gives the list-level solver. |
| What do the purchased edges realize? | [Routing](KSum/Routing.lean) supplies paths and recovers exactly the requested count. [Partition](KSum/Partition.lean) proves equality with independent tree pricing. [Output](KSum/Output.lean) proves exact coverage, absence of extraneous components and transport along input numberings. |
| Why does K2 hold? | [Gap](KSum/Gap.lean) constructs a dual from a minimum-potential state. See `k2_chain`, `lp_minimum` and `minimum_gap`. Only this existence argument chooses a global minimum of the search potential. |

## Reading the guarantees

Vertex numbers and edge positions distinguish parallel physical IDs. Graph and list sizes use unary headers, with binary numerical fields. The input carries the precision as positive integers $a\le b$ for $\varepsilon=a/b$. The theorem concerns encodings of legal instances. The [rejection theorem](KSum.lean) uses $k\le |T|$. Unused vertices are omitted and isolated terminals count. The public answer gives edge IDs, a rational value and a list of rational masses with label vectors aligned to the terminal list. The program works with explicit routes and finite search. No optimal forest, dual solution or stopping certificate is supplied. `Readback.check` tests one inequality for a supplied column and connecting support. Efficient separation for arbitrary dual vectors is outside the claim.

The Lean search counts users of physical edges. The paper counts fresh copies. Lean also permits repeated leaf labels, hashes partition labels by integer binning and includes all root positions. The light-edge test uses a strict inequality at right endpoints. The proofs establish the output guarantee for this variant. K2 uses a direct minimization argument in place of the paper's limit in precision.
