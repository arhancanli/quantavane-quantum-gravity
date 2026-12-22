Ancillary files for "When can a Bell pair be removed? Constraints on non-superbalanced holographic entropy inequalities"
Arhan Canli (Quantavane), 22 December 2026. Data: CC BY 4.0. Code: MIT licence.

Everything here is plain JSON and Python 3, standard library only, integers only. No option is needed:
    python3 check_graphs.py          less than 1 second
    python3 check_certificate.py     a few seconds
    python3 check_examples.py        less than 1 second
    python3 check_JC.py              about 2 seconds
    python3 check_facets5.py         less than 1 second
    python3 test_tamper.py           about half a minute; runs the five checkers on the files and on altered copies
Each checker prints ACCEPTED and ends with exit code 0, or stops with an error and another exit code. Do not use python -O (the tests are assert
statements, and the programs refuse to start with -O). Hashes: shasum -a 256 -c MANIFEST.sha256

Conventions. The parties are A, B, C, D, E, F, G, O; O is the purifier. A list of entropies has the entry number sum of 2^k over the parties in the
region, where k is the place of the party in the list (A = 0, B = 1, ...). Entry 0 is the empty region. A graph has vertices 0, 1, ...; an edge is
[vertex, vertex, weight]; "party_vertex" says which vertex is which party. b_AB is the entropy vector of a Bell pair shared by A and B.

graph_Sstar.json            S = the vector S* (second data line of the file HEC7_NBE_200000_Entropy_Vectors.txt of arXiv:2611.21726), and a graph with
                            49 vertices that realises it.
certificate_Sstar.json      Certificate that S* - b_AB is not realisable. B is the purifier, regions are strings of the other seven parties.
                            "labels": all 140 labels allowed by (L1) to (L3) for the vector 2(S* - b_AB); a label is given by its minimal regions, so x_J = 1
                            if J contains one of them. "a": the numbers a_J that are not 0. "cuts": region J, number b, and U = numbers of the labels in the
                            set, counted from 0. A certificate is not unique: a copy with slightly larger a_J is also a certificate, and is accepted.
                            check_certificate.py FILE JCFILE, with the file of arXiv:2611.21726 named above, also confirms that S* is its second data line and
                            counts on how many of its 200,000 vectors the inequality with these coefficients fails (4,372; about 15 seconds).
graph_JC.json               The graph of Figure 1 and inequality (14) of arXiv:2611.21726v1, with its contraction map, as read by us from that paper.
graphs_merged.json          Key XY: the parties X and Y of the graph in graph_JC.json are identified. "target" = S - b_AB for the identified graph, and a graph
                            that realises it. 15 pairs.
example_four.json           The inequality with nine parties and four negative regions, and a graph. "labels"[q] = cube vertex of party q, as a number whose
                            binary digit i-1 is the coordinate i; "p"[k][x] = value of p_(k+1) at x. The graph has the "cube_edges" and an edge of weight 1
                            from each party q to its label. A is at 2^m - 1 and B at 0.
example_three.json          The same for eleven parties and three negative regions.
facets_five_parties.json    One facet from each of the eight classes for five parties A, ..., E and the purifier, from the public catalogue of
                            S. Hernandez-Cuenca. The checker does not prove that the list is complete.
emptied/                    Integer contraction maps for the 42 inequalities made from the seven published facets of arXiv:2611.21726 by emptying one party and removing
                            the Bell part. facets7.json has the facets as printed there. python3 verify.py --full and python3 verify2.py accept all 42; tamper.py alters copies.
mincut.py                   Minimum cuts. Every value is proved by a flow of the same value.
