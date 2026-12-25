# Which entanglement patterns can come from a classical spacetime?

**Arhan Canli** (Quantavane). Holographic entropy cone, version 1.4, 26 December 2026 (version 1.0: 22 December 2026). Preprint: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

**The question.** Is every six-party holographic entropy inequality, other than subadditivity, superbalanced (free of area-law
divergences)? Ju and Czech (arXiv 2611.21726) showed that the answer is no for seven parties and left six open.

**Status: still open.** This repository does not settle it. It proves restrictions that any six-party exception has to meet.
Nor is this a complete theory of quantum gravity.

## The question on graphs
Take a graph with nonnegative weights. The entropy S(X) of a set X of terminals is the weight of its minimum cut. Let 2g = I(A:B). Is S minus g Bell pairs
of A and B again the entropy vector of a graph? Six-party superbalance is this question with five terminals besides A and B.

## What is proved
Every theorem in this table holds for any number of parties and is proved in Lean 4 with the three standard axioms only.

| | Statement | New? |
|---|---|---|
| A | A facet that is positive on the Bell pair AB, other than subadditivity, has at least four positive regions separating A from B | not found in print |
| W | If every component of the wedge of AB, without A and B, has at most one loop, the Bell pair can be removed | not found in print; Bartłomiej Czech and Xin-Xiang Ju told us that they already knew the result for graphs with one loop (private communication, 23 December 2026) |
| E | If the negative regions separating A from B are covered by two chains, the Bell part can be removed, so an exception has three pairwise incomparable ones | statement not found in print; a corollary of the Karzanov-Lomonosov locking theorem (1978) and a small-steps lemma |
| L, C, D | One chain, two negative regions, two chains without non-separating negative regions | special cases of E |

Also here:
- **Sharpness, exact integers.** Four pairwise incomparable negative regions fail with nine parties, and three fail with eleven. So E cannot be improved for
  every number of parties at once. Both examples are proved in Lean 4. Not found in print.
- **Theorem K (not in Lean).** If no three negative regions cross pairwise, an inequality is valid exactly when it is nonnegative on all Bell pairs. A corollary of locking.
- **An exact certificate** that one seven-party vector of Ju and Czech stops being realisable once its Bell pair is removed (77811488 > 77719766,
  140 labels, three programs). That such vectors exist is their result.
- **The seven published exceptions with one party emptied, exact.** All 42 inequalities stay valid after the Bell part is removed: integer contraction maps, two
  checkers (`paper/anc/emptied`). Ju and Czech knew this; the explicit certificates are the addition. It says nothing about other inequalities.
- **Light cones.** The light-cone (majorization) test is the inequality evaluated on star graphs (Lean 4). Assuming Einstein gravity, the null energy condition and the
  first-order area rule at each fixed regulator, no violation of a valid inequality appears at first order around the vacuum, also if regions touch. The conclusion was
  stated before by Grimaldi and Headrick (arXiv 2610.33905); the proof with explicit regulators is the addition.

## What is only numerical
- 3,807,774 catalogued six-party rays: only the Bell pair has pairwise mutual information. Weak evidence; `notes/LOG.md` says why.
- The searches in `hec6/lane5` never found a known failure, so their zeros mean nothing.

## What is left
An exception at six parties needs at least four separating positive regions and three pairwise incomparable separating negative ones. Those triples come in
15 types, all open. `notes/STATE_QG1.md` has the exact state.

## Where things are
| Folder | Contents |
|---|---|
| `paper/` | The paper (`main.pdf`), two internal check reports with the reply, and `anc/`: data with checkers that use only the Python standard library |
| `lean/` | 39 Lean files, `lakefile.toml`, and the logs of rebuilds on a second machine with a replay through Lean's kernel (`lean/kaggle_replay/out`) |
| `hec6/` | Programs that decide realisability, exact graphs, certificates, searches and review programs |
| `lcc/` | Light-cone test and its 21,420 certificates |
| `prior_art/` | Checks of the results that follow from the locking theorem |
| `notes/` | State, dated log, proofs, internal check reports, prior-art searches; start with `notes/README.md` |
| `external/` | Where to get the published data that is not ours |

`notes/QG1_LANE6.md` and `hec6/lane6` are unfinished and unreviewed. Nothing in them counts.

## Check it
```sh
pip install -r requirements.txt
tools/run_checks.sh                 # 15 exact checks, about a minute
cd lean && lake exe cache get && lake build     # needs elan; downloads Mathlib
```
[The workflow "Lean proof"](https://github.com/arhancanli/quantavane-quantum-gravity/actions/workflows/lean.yml) builds all Lean files from the sources on a GitHub machine, prints the axioms and replays the files
through Lean's kernel.

Other programs need `export QG_ROOT=$PWD` from the top folder, and some need the files listed in `external/README.md`. The rebuild on a second machine used the same
Lean version, Mathlib commit and file list as `lean/lakefile.toml`. `lean/REPLAYED.sha256` has the hashes of the files it accepted.

## How new this is
"Not found in print" means what it says. Searches on 22 December 2026 covered arXiv, INSPIRE, the public catalogue of the cone, Physics Commons and the multiflow literature, including the
full text of the 31 papers that cite Headrick, Held and Herman (arXiv 2008.03197). One survey (Lomonosov, Discrete Applied Mathematics 11, 1985) could not be consulted. After version 1.2 we found a related preprint by Dehao Lin ([hexagon 2612.00419](https://hexagonmath.org/abs/2612.00419), 4 December 2026) with lower bounds for the number of cycles in graphs with a given entropy vector; version 1.3 cites it. Its statements and Theorem W do not contain each other. Version 1.4 (26 December 2026) adds a reference to a preprint by Nathan Orlando Gowda ([Zenodo 25474333](https://doi.org/10.5281/zenodo.25474333), 21 December 2026) on splitting networks into Bell pairs and perfect tensors; no theorem, proof, Lean file or program is changed. If you know an earlier source, please open
an issue and it will be credited.

## Author and use of AI
Author: Arhan Canli (Quantavane, arhan@quantavane.com), who takes responsibility for the content.

AI tools were used for assistance in all parts of this work: finding and writing the proofs, the Lean files, the programs, the literature search, the internal checks and the text. Lean checks the proofs of the
theorems in the table above, so those proofs do not rest on trusting the tools. The internal reviews are not peer review, and nobody outside Quantavane has reviewed this work yet.

## Licence and citation
Copyright (c) 2026 Arhan Canli (Quantavane). The paper, proofs, notes and data are under CC BY 4.0 (`LICENSE`), and the code is under the MIT licence (`LICENSE-CODE`). You may use both if you
credit the author.

```bibtex
@misc{canli-bell-pair-2026,
  author       = {Canli, Arhan},
  title        = {When can a Bell pair be removed? Constraints on non-superbalanced holographic entropy inequalities},
  year         = {2026},
  howpublished = {\url{https://github.com/arhancanli/quantavane-quantum-gravity}},
  note         = {Preprint; Lean 4 proofs, certificates and programs}
}
```
