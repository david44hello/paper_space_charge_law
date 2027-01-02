# Conditional inequalities for smooth diode potentials and non-periodic kinetic flows

Dave Goel

This Lean 4 project compares eight conditional results from [version 2 of the paper](https://doi.org/10.5281/zenodo.25649278). Two inequalities concern the potential in a diode. Six results bound the current under assumptions on the geometry and the flow. These include the planar current deficit and ceiling, one direction of rigidity for a nonempty anode, the coarea bound, relativistic bounds for each admissible exponent and injected-beam bounds for specified splits.

The [scope and hypotheses](lean/README.md) distinguish the comparisons from the other [library results](lean/WHAT_TO_READ.md). The comparisons assume smooth non-periodic data. They exclude periodic cells, the converse rigidity implication, unbounded gradients at sharp tips, the final radial and infinite-slab bounds, optimization and asymptotic limits.

## Checking the proofs

```bash
cd lean
bash scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. New material is licensed under [CC-BY-NC-SA-4.0](LICENSE). Earlier material retains its Apache 2.0 terms as described in [NOTICE](NOTICE).
