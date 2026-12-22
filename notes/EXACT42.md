# The 42 emptied seven-party facets, minus their Bell part: exact

Lane exact42, 22 December 2026, 18:58 to 19:32. Written inside this folder only; nothing committed, nothing public.

## Result
**EXACT (computer proof, integers).** For each of the 7 published facets F_i of Ju-Czech (arXiv 2611.21726, supplement B.3) and each of the 6 parties v in {C,D,E,F,G,O}:
put S(Rv)=S(R) in F_i, and subtract (e(bell_AB)/2)(S(A)+S(B)-S(AB)). The result e'' is a valid inequality, e''(S) >= 0 for the min-cut entropies of every graph.
All **42 of 42** have an integer contraction map with the original integer coefficients (no scaling needed). None turned out to be not valid.
Not refereed yet by a fresh reader. This is about 42 concrete inequalities; it does not decide CLAIM(5).

## Intuition
A valid inequality has, by LP duality, a real contraction map on the labels that nested and disjoint minimum cuts allow. Each e'' is superbalanced (all 21 Bell values are 0, exact), so for two
parties p, q the distance of their labels equals the distance of their images. Every label on a shortest path between two party labels then has most of its image forced. This fixes 70 to 88 percent of
the values before any search, and the rest is a small integer constraint problem. The hypothesis that does the work is superbalance; the seven facets minus Bell part at eight parties
are superbalanced for A,B too and still fail, so superbalance alone proves nothing. The map is the proof.

## Step 1: the proved theorems settle none of the 42 (EXACT, `theorems.py`, `theorems.json`)
- Theorem A needs at most 3 positive regions that separate A from B. The 42 have 6 to 9.
- Theorem E needs the negative separating regions covered by two chains. All 42 contain three pairwise incomparable ones.
- Corollary K needs no three pairwise crossing negative regions. The 42 have 13 to 116 crossing triples. (Its other hypothesis, Bell values >= 0, holds: all are 0.)
- Cancellations and repeated regions after emptying are taken into account (equal regions are collected first). None is zero. e(bell_AB)=2 in all 42.
- As written there are 37 different inequalities: 1D=2D, 1G=2G, 3E=6E, 3F=4F=6F. They are also 37 orbits under relabelling of the seven parties. None is itself a facet in the six-party catalogue.

## Step 2: exact certificates (`certs/<facet><party>.json`, 42 files, 1.6 MB)
Statement, definition of the labels and the full proof that a map implies the inequality are in the header of `verify.py`. Sizes: 216 to 1718 labels, 684 to 8093 single flips,
11 to 17 positive and 17 to 24 negative regions, coefficients at most 10. Label, flip and region counts equal those of the floating-point run in all 42 cases.
- `verify.py`: standard library, integers. Recomputes e'' from `facets7.json`, lists the labels again, tests parties and flips; with `--full` all pairs of labels. 42 of 42 accepted.
- `verify2.py`: second program, no shared code (all 2^m masks, threshold cuts as bit sets, all pairs, functional evaluated on indicator vectors). 42 of 42 accepted. It also evaluates the 42 on 72
  random integer graphs by brute force: smallest value 0 (sanity check of the definitions only).
- `facets7.json` was read from the TeX source by two different parsers (`ineqs.py` and `lcc/lcc_test.py`), which agree.
- `tamper.py`: 10 kinds of alteration on every certificate, 417 altered copies, all rejected by both verifiers.

## Controls (`controls.py`, `controls7.json`): EXACT
The seven facets minus their Bell part at eight parties must get no certificate. For each there is an integer graph with a negative value, with entropies computed as flows matched by cuts:
facets 0, 1, 2 and 5 on the graph G_0 of Ju-Czech (for 5 with the parties relabelled), value -2; facets 3, 4 and 6 on one graph with 26 vertices, 48 edges, weights at most 4, value -4. So no
certificate can exist. The search program was run 15 s each on six of them and returned nothing (facet 5 has 3460 labels and was skipped for memory); that alone would prove nothing, the graphs do.

## Second route: sums of catalogued facets
**EXACT identities, 42 of 42:** e'' is a sum with positive rational coefficients of 8 to 26 catalogued six-party facets (relabelled). Exact sums 42 distinct catalogue rows used 50 max denominator 16 terms per case 8 to 26.
Files: `decompose.py` (search), `decomp/`, `sums42.json`, `check_sums.py` (integers, standard library). The identities are EXACT. As a proof of validity this route rests on the validity of the
catalogued facets (Hernandez-Cuenca's six-party list, commit 695490ac), which was not checked again here. The maps of step 2 do not need it.

## Credit, to settle before any public word
The TeX source of 2611.21726 contains a commented-out remark (supplement, after the last facet) that after reducing one party none of their seven-party facets stays a facet and that "each reduced inequality
can be decomposed into subadditivity and superbalanced facets of the corresponding N=6 HEC". That is the statement of this lane without data. It is not in the compiled paper, but the authors knew it. Our
part is the explicit certificates. The method (contraction maps) is Bao et al. 2015; the smaller label set is that of Proposition "cert" in our paper.

## How it was found, how to re-run
`python3 build.py <supplementary.tex>` (facets7.json) ; `c++ -O3 -march=native -o cp cp.cpp` ; `python run.py <supplementary.tex> 25 1 <folder>` (numpy; one process, under 100 MB; under 20 s per case,
5D needed seed 2 and 179 s) ; `python3 verify.py --full` (25 s) ; `python3 verify2.py` (5 s) ; `python3 controls.py` ; `python3 tamper.py` ; `python3 check_sums.py`. Hashes: `MANIFEST.sha256`.
Logs in `work/`. Machine rule: once, for about a minute, a re-run check overlapped with the sum search (two small processes instead of one).

## Next
1. A fresh referee reads `verify.py` (header and code) and `facets7.json` against the TeX.
2. If wanted for the paper: replace "NUMERICAL, minimum 0 within 4e-9" by "EXACT, 42 integer contraction maps", add the credit line above, copy certs, verifiers and MANIFEST to `anc/`.
3. The same program can produce exact maps for other numerical "stays valid" statements of the round (up to about 1700 labels locally).
