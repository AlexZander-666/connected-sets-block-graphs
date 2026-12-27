# Connected sets in block graphs with a prescribed number of blocks

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

For every finite simple connected block graph of order n ≥ 2 with exactly b blocks, count each nonempty vertex set inducing a connected graph once. Bridges are blocks. The paper treats the first minimum and maximum and their equality cases, in the direction proposed in [Section 5.3(3)](https://arxiv.org/pdf/2612.02504v1#page=17). It makes no priority claim.

## Reproduction

Use Linux, Python 3.12, Git, Lean 4.33.1 and the nine Git checkouts pinned in [lake-manifest.json](lean/lake-manifest.json). Prepare the dependencies in a separate checkout of lean/ with the matching toolchain and Mathlib cache. Preserve the manifest. Set LEAN_HOME to the toolchain prefix containing bin/lean and bin/leanchecker and LEAN_PACKAGES to the absolute path of the prepared .lake/packages. From this directory run the following command with a new output path.

    python3 -IBu verify.py ../fresh > ../build.log 2>&1

This builds all project modules in dependency order with one worker, checks exported declarations against expected-types.txt, replays each module, and runs fault and finite controls. Dependencies use existing compiled objects from revision-checked trees. Rebuilding those objects is outside the recorded check. tests/extremes.py accepts n and b, with an optional --blocks flag. Run python3 -IB tests/extremes.py 6 3 --blocks to obtain 30 and 41.

[Contract.lean](lean/Contract.lean) states the combined target Block20.Claim and its proof Block20.certified. See Bridge and Main for the translation, feasibility, bounds, attainment and uniqueness, Weights and Recover for the rooted extension, and Sources for root counts. The bit-operation analysis is a paper argument. No external computation supplies a premise. The exact small tests are separate from the proof.

Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding, formalization and drafting. Xiaojuan Luo oversaw the research direction. Code is licensed under Apache-2.0. The paper is licensed separately.

## Article and verification record

Read the [article](paper/paper.pdf) or its [TeX source](paper/paper.tex). The article remains under the authors' copyright. [Build record](evidence/run.json), [full types](evidence/types.txt), [kernel transcript](evidence/kernel.txt) and [build output](evidence/build.log) document the local replay. The extra module Contract states the unweighted problem in one proposition. For the extension with positive weight increment see Block20.envelope_all and Block20.recover_each. Block20.endpoint and Block20.one_block handle the boundaries. The audit prints the types of all named theorems, definitions and structures. Proof terms for the fields of a structure may be suppressed in the displayed bodies. No external computation is an assumption in the proof.
