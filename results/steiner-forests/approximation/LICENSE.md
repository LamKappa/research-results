# Rights and reuse

Chang Xu maintains this release through the LamKappa account. The following licenses apply to the extent of the rights he holds in the original material.

- The manuscript (PDF and TeX), documentation, figures and original numerical data are available under [Creative Commons Attribution 4.0 International](licenses/CC-BY-4.0.txt). This includes the numerical certificate data embedded in the formal sources.
- The original Lean code, Python programs and associated software configuration are available under the [Apache License 2.0](licenses/Apache-2.0.txt).

Credit the work by title and version, retain applicable notices and identify changes. Third-party materials retain their own terms.

## Earlier editions and changes

* *A 1.6885-Approximation for Steiner Forest*, AI-generated research manuscript, [version 2](https://github.com/LamKappa/research-results/tree/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation) in LamKappa/research-results, supplies parts of the exposition, figures, arguments and implementation. Its [notice](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/LICENSE.md) specifies [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the manuscript, documentation and certificate data and [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0) for the original code. Version 3 revises the coefficient, algorithms, analysis, table data, resources and proof checks. The [scope record](model.md) retains the problem definition and information assumptions. Its final section describes the common computational model, with the resource bounds moved to the [results page](README.md#resource-bounds-in-v3).
* The typography adapts the AI-generated [steiner-forests/paper/v1 layout](https://github.com/LamKappa/research-results/tree/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper) under CC BY 4.0. The title, metadata, contents, figures and bibliography have been replaced. The TeX source retains this notice. The original layout sample is omitted.

## Source-code change notice

The [file list](verification/changes.json) records each formal input in this modified edition. The unchanged set includes the graph interface, selected list and machine lemmas and build configuration. The changed files at existing paths update the entry queries, dependencies and graph vocabulary. The v3 source tree under **formal/RP/SF167/** combines new work and adaptations from the earlier **RP/SF85/** and **RP/Tempo/** libraries, including changes to names, constants, mask processing, order pricing, refund bounds, LP output, sampling and program proofs. A changed path alone says nothing about mathematical originality. The [input digests](verification/inputs.json) identify the precise files. The checking programs and compact certificate streams belong to this edition.

The [toolchain](formal/lean-toolchain) and [dependency manifest](formal/lake-manifest.json) identify third-party software. Its terms remain separate. No third-party papers, dependency trees, executables or compiled proof objects are included.
