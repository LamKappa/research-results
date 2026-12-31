# Rights and reuse

**A Deterministic 1.6563-Approximation for Steiner Forest**  
AI-generated research manuscript · steiner-forests/integer-optimum/v1  
Maintained by Chang Xu through the LamKappa account.

The following terms apply to the extent of the rights held in the original material.

* The manuscript (PDF and TeX), documentation, original figures, research diagram and original numerical data are available under [Creative Commons Attribution 4.0 International](licenses/CC-BY-4.0.txt). This includes the underlying numerical certificate data encoded in the proof files.
* Original Lean and Python code and associated software configuration are available under the [Apache License 2.0](licenses/Apache-2.0.txt).

Credit the work by title and version, preserve the relevant notices and identify changes. The [contribution statement](AI.md) describes the research roles. Third-party materials retain their own terms.

## Adapted material

* [*A 1.67835-Approximation for Steiner Forest*, version 3](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) is the immediate mathematical and software predecessor. This edition reuses and adapts parts of its text, notation, graphics, model description, proof arguments and implementation. The [preceding notice](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/LICENSE.md) covers the earlier material, including the previous adaptation of [version 2](https://github.com/LamKappa/research-results/tree/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation). The earlier paper and data use CC BY 4.0 and the original software uses Apache 2.0. Changes in this edition include the objective of comparison, stopping trials, price tests, structural arguments, numerical certificate, diagrams and verification records.
* The typography adapts the [steiner-forests/paper/v1 layout](https://github.com/LamKappa/research-results/tree/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The title, metadata, figures, references and mathematical contents were replaced. The TeX source carries this credit. This use is confined to presentation.
* The PDF text mappings adapt [the Unicode definitions in the three-windows paper, version 1, lines 37–70](https://github.com/LamKappa/research-results/blob/offline-rtsp/three-windows/v1/results/offline-rtsp/three-windows/paper.tex#L37-L70) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The mappings cover the large symbols and delimiters in this manuscript and distinguish the double-struck letters in their own font. This reuse concerns text extraction only.
* These releases are maintained by Chang Xu (LamKappa). External mathematical work is cited in the paper. The release contains no copies of third-party research papers.

## Software changes

The [source comparison](verification/baseline.json) lists the inputs taken from the previous forest development, new paths, the replaced entry file and the omitted modules. Of the main project's inputs, 1,357 Lean files and three configuration files are unchanged. This edition replaces `formal/Candidate.lean` to state the deterministic integer guarantee and adds 1,112 modules under `formal/RP/SF165/`. These include adaptations of earlier proofs with new parameters, algorithms and obligations. A new file path alone does not establish originality. The [complete input list](verification/inputs.json) also includes six separate inspection programs under `formal/Audit/`. This edition adds the verification driver, cost and price checks, and a new text representation of the price table.

The [Lean toolchain](formal/lean-toolchain) and the [dependency lock](formal/lake-manifest.json) identify software needed to rebuild the proof. The dependencies remain under their separate licenses. Dependency checkouts, tool binaries and compiled proof objects are not included.
