# N16 · Bell violation by the vacuum at large separations

[Open Quantum Problems N16](https://openquantumproblems.com/p/N16) asks whether the vacuum of a massive free scalar field in 3+1 dimensions can violate CHSH between regions arbitrarily far apart, that is, whether $`\beta\gt 1`$ occurs at arbitrarily large separation.

**Answer: yes, if the regions may be large.** For two opposite wedges a violation occurs at every distance $`d\gt 0`$. For two double cones at distance $`d`$ it occurs once their radius is large enough.

**Status, 22 December 2026: proved in Lean 4, with a written proof in [the paper (PDF)](output/pdf/N16.pdf). Not peer reviewed.**

| Result, for every mass $`m\gt 0`$ | Paper | Lean |
| --- | --- | --- |
| **Everything below in one statement** | Sections 1, 2, 7 | `N16.vacuum_bell_correlations` in [N16/Main.lean](N16/Main.lean) |
| $`\beta\gt 1`$ for two wedges at any distance $`d\gt 0`$ | Theorem 1 | `N16.wedge_violation` in [N16/Main.lean](N16/Main.lean) |
| $`\beta\gt 1`$ for two double cones at distance $`d`$ with radius $`R\ge R_0(m,d)`$, in any direction | Corollary 2 | `N16.one_lt_bellCorrelation_doubleCones` in [N16/Main.lean](N16/Main.lean) |
| The field system in these theorems exists | Section 2 | `N16.freeFieldVacuum_exists` in [N16/Field/Existence.lean](N16/Field/Existence.lean) |
| The two algebras commute | Section 7 | `N16.localAlgebra_commute` in [N16/Regions/Commute.lean](N16/Regions/Commute.lean) |

No result from the literature is assumed. The proof uses only Lean's three standard axioms.

## Lean files

- [N16/Main.lean](N16/Main.lean): the main theorems.
- [N16/Field](N16/Field): definitions of the field, the one-particle space, and existence of the vacuum.
- [N16/Violation](N16/Violation): the observables, the wave packets, and the CHSH value.
- [N16/Regions](N16/Regions): locality, and the step from wedges to double cones.

Each file names the section of the paper that it proves.

## Relation to other work

- **PSI, October 2026.** The catalogue lists a claimed proof that $`\beta=1`$ for two double cones of radius $`R`$ at centre distance $`L\ge C_*R`$, with a very large constant $`C_*`$. That is the case of regions of fixed size, which is not treated here. The proof here does not use it.
- **Bo Chen, 19 December 2026.** [An earlier positive answer with a Lean proof](https://github.com/OpenRSI-Foundation/physics-commons/issues/3813) measures distance by the smallest spacetime interval between the regions and uses regions that last for a very long time. By its own account it leaves open the case of wedges at a large distance, which is Theorem 1 here.

I have not checked the proofs of either.

## Check it

Install [elan](https://github.com/leanprover/elan). `lean-toolchain` selects Lean 4.33.0 and `lake-manifest.json` pins Mathlib v4.33.0.

```sh
lake exe cache get
lake build                       # all proofs
lake env lean Audit.lean         # fails if any declaration uses more than the three standard axioms
lake env leanchecker N16.Main    # replays a compiled module in Lean's kernel; same for the other modules
```

The expected output of `Audit.lean` is in [output/audit.txt](output/audit.txt).

The source of the paper is [N16.tex](N16.tex). `tectonic N16.tex --outdir output/pdf` builds the PDF with [Tectonic](https://tectonic-typesetting.github.io/).

## Licence of copied code

The section `FreeFieldDefinitions` of [N16/Field/Defs.lean](N16/Field/Defs.lean) is copied unchanged from the [PSI formalization](https://github.com/physical-superintelligence/oqp-batch-2026/tree/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp12-vacuum-bell-correlations), Copyright 2026 Physical Superintelligence PBC, under the Apache License 2.0. The licence text and PSI's notice are in [third_party/psi](third_party/psi).
