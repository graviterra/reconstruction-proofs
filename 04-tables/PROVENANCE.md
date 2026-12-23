# Origins of the score tables

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

Each source hash in the [Lean file](TetraStereo/Examples.lean) refers to the corresponding local JSON file. The [archived checks directory](https://github.com/graviterra/mathematics/tree/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/research/replication-reconstruction/checks) supplies the first nine files. When no complete list of first wins was included, the list was derived and verified inside the certificate. The translation from JSON into Lean is a source preparation step. The kernel checks the embedded integer data.

The other ten tables supply all missing four-probe budgets between 1 and 11. Budgets 1, 2 and 4 use the cube construction from construct.py with one, one and two anchors respectively. For 3 and 5 we used the four-cycle from Section 20 and the transport from Section 2 of FOUR-PROBES.md. Each row separates its own contact from the others and the image of the all-ones vector, with integer coefficients chosen by clearing denominators. Budgets 6 and 8 use first_wins.py. Budgets 9, 10 and 11 use thirteen.py. The archived four-probes-seven.json provides budget 7.

Candidate certificate trees were found with linear programming and converted to integer inequalities. Only the embedded data and proof terms are needed to verify them. No numerical solver accuracy assumption occurs in the statements.

| Declaration | Input | Budget | Rivals | First wins | Largest entry |
| --- | --- | ---: | ---: | ---: | ---: |
| fourteen | [four-probes-fourteen.json](data/four-probes-fourteen.json) | 29 | 14 | 1 | 300 |
| thirteen | [four-probes-seven.json](data/four-probes-seven.json) | 7 | 13 | 1 | 36 |
| fiftyEight | [six-probes-ten.json](data/six-probes-ten.json) | 10 | 58 | 5 | 238 |
| fiftyNine | [six-probes-59.json](data/six-probes-59.json) | 10 | 59 | 3 | 733 |
| sixtyTwo | [six-probes-62.json](data/six-probes-62.json) | 65 | 62 | 1 | 2254 |
| rankFour | [six-probes-rank-four.json](data/six-probes-rank-four.json) | 74 | 59 | 4 | 28937202 |
| fiftyThree | [six-probes.json](data/six-probes.json) | 6 | 53 | 7 | 75 |
| earlier | [six-probes-earlier.json](data/six-probes-earlier.json) | 6 | 53 | 7 | 520 |
| fortyThree | [six-probes-four.json](data/six-probes-four.json) | 4 | 43 | 15 | 57 |
| budget1 | [budget1.json](data/budget1.json) | 1 | 4 | 6 | 17 |
| budget2 | [budget2.json](data/budget2.json) | 2 | 7 | 7 | 23 |
| budget3 | [budget3.json](data/budget3.json) | 3 | 12 | 5 | 13 |
| budget4 | [budget4.json](data/budget4.json) | 4 | 11 | 3 | 57 |
| budget5 | [budget5.json](data/budget5.json) | 5 | 12 | 5 | 24 |
| budget6 | [budget6.json](data/budget6.json) | 6 | 12 | 3 | 80 |
| budget8 | [budget8.json](data/budget8.json) | 8 | 12 | 3 | 93 |
| budget9 | [budget9.json](data/budget9.json) | 9 | 13 | 1 | 44 |
| budget10 | [budget10.json](data/budget10.json) | 10 | 13 | 1 | 26 |
| budget11 | [budget11.json](data/budget11.json) | 11 | 13 | 1 | 53 |

## Generator inputs

- construct.py at cde15c76904f8475f534d4298d054c823940d4cfc90b7ec920ec5236b55c61f7
- first_wins.py at 1f03324e65bb8c07fa0e10e7652c087d98ec87c7295baa265d1833e144778b27
- thirteen.py at 0ba8061cb415fe464f85383baa3d3f121a1620c022d5714ff7f90eff9ce8edad
