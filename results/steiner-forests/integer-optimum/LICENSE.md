# Rights and reuse

**A Cost-Dependent LP Bound for the 1.6563-Approximation to Steiner Forest**  
AI-generated research manuscript · AI research candidate · steiner-forests/integer-optimum/v3

Maintained by Chang Xu through the LamKappa account.

The following terms apply to the extent of the rights held in the original material.

* The manuscript (PDF and TeX), documentation, original figures, research diagram and original numerical data are available under [Creative Commons Attribution 4.0 International](licenses/CC-BY-4.0.txt). This includes the underlying numerical certificate data encoded in the proof files.
* Original Lean and Python code and associated software configuration are available under the [Apache License 2.0](licenses/Apache-2.0.txt).

Credit the work by title and version, preserve the relevant notices and identify changes. The [contribution statement](AI.md) describes the research roles. Third-party materials retain their own terms.

## Adapted material

* The [first version of this paper](https://github.com/LamKappa/research-results/tree/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum) is the source of the deterministic forest algorithm, the original proof scripts, its figures, its numerical data and much of the text. Version 2 reorganizes the exposition, adds a linear relaxation and its proof, supplies the printed reconstruction data, and adds the new formal program and audits. It states the [hypotheses for the auxiliary comparison](proof.md#scope-of-the-physical-comparison) explicitly. The [model description](model.md) removes an obsolete section reference. The input, accounting rules and original forest output remain unchanged. The original [notice](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/LICENSE.md) and the terms specified there continue to apply.

* [*A 1.67835-Approximation for Steiner Forest*, version 3](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) is an earlier mathematical and software source. The first version reuses and adapts parts of its text, notation, graphics, model description, proof arguments and implementation. The [preceding notice](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/LICENSE.md) covers the earlier material, including the previous adaptation of [version 2](https://github.com/LamKappa/research-results/tree/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation). The earlier paper and data use CC BY 4.0 and the original software uses Apache 2.0. Changes in the first version included the objective of comparison, stopping trials, price tests, structural arguments, numerical certificate, diagrams and verification records.
* The earlier layout adapted the [steiner-forests/paper/v1 layout](https://github.com/LamKappa/research-results/tree/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The title, metadata, figures, references and mathematical contents were replaced. The TeX source carries this credit. This use is confined to presentation.
* The PDF text mappings adapt [the Unicode definitions in the three-windows paper, version 1, lines 37–70](https://github.com/LamKappa/research-results/blob/offline-rtsp/three-windows/v1/results/offline-rtsp/three-windows/paper.tex#L37-L70) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The mappings cover the large symbols and delimiters in this manuscript and distinguish the double-struck letters in their own font. This reuse concerns text extraction only.
* These releases are maintained by Chang Xu (LamKappa). External mathematical work is cited in the paper. The release contains no copies of third-party research papers.

## Software changes before version 2

The [source comparison for version 1](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/verification/baseline.json) lists the inputs taken from the previous forest development, new paths, the replaced entry file and the omitted modules. Of the main project's inputs, 1,357 Lean files and three configuration files are unchanged. The first version replaced `formal/Candidate.lean` to state the deterministic integer guarantee and added 1,112 modules under `formal/RP/SF165/`. These include adaptations of earlier proofs with new parameters, algorithms and obligations. A new file path alone does not establish originality. The [base input list](verification/base-inputs.json) also includes six separate inspection programs under `formal/Audit/`. The first version added the verification driver, cost and price checks, and a new text representation of the price table.

The [Lean toolchain](formal/lean-toolchain) and the [dependency lock](formal/lake-manifest.json) identify software needed to rebuild the proof. The dependencies remain under their separate licenses. Dependency checkouts, tool binaries and compiled proof objects are not included.

## New files and modifications in version 2

Version 2 keeps the earlier 2,470 Lean modules and their three configuration files unchanged. The 36 new modules under [RP/SF165LP](formal/RP/SF165LP), the entry [Journal.lean](formal/Journal.lean), the [seven additional checks and audit tools](verification/lp/checks.json) and the Python tools implement and check the new comparison. Parts of the code adapt the old order, resource, and matrix routines. The checker also uses an audit of dependencies and the three permitted Lean axioms. Version 2 revises the verification entry point, adds a way to reconstruct the price solution from the printed data and updates the accompanying documentation. The [supplement](verification/lp/additional.json) identifies the new proof files.

The rights notice covers the material provided here subject to the respective permissions of its contributors. The toolchain, external libraries and referenced articles are separate works. No grant of rights in third-party material is implied.
