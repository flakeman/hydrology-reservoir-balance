# Reservoir Water Balance & Dam Safety Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25655680.svg)](https://doi.org/10.5281/zenodo.25655680)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of **reservoir mass conservation**, multi-step dam safety invariants, spillway overflow, and a formal spill counterexample (`leanprover/lean4:v4.38.0-rc2`).

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Agriculture & Environment / `Hydrology`

## Library Overview (`HydrologyLibrary.lean` / `Module/Proof.lean`)

**3 documented structures:** `ReservoirParams`, `ReservoirState`, `FluxStep`.

**10 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
1. `nextStorage_conservation` — exact mass balance `S' - S = inflow - outflow`.
2. `nextStorage_nonneg` — no emptying guard.
3. `nextStorage_le_sMax` — no spill guard.
4. `nextStorage_idle` — balanced fluxes keep storage constant.
5. `nextStorage_rising` — storage strictly rises when `inflow > outflow`.
6. `nextStorage_falling` — storage strictly falls when `outflow > inflow`.
7. `spillVolume_nonneg` — non-negative spillway excess.
8. `schedule_safe` — inductive dam safety along any valid finite flux schedule.
9. `spill_counterexample` — formal proof that ignoring the spill guard overflows `sMax`.
10. **`reservoir_balance_e2e`** — end-to-end conservation, bounds, and zero-spill theorem.

### Verification Status
- `lake env lean HydrologyLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Quick Start
```bash
git clone https://github.com/flakeman/hydrology-reservoir-balance.git
cd hydrology-reservoir-balance
lake env lean HydrologyLibrary.lean
```

## Citation
```bibtex
@software{kulanov2026_hydrology_reservoir_balance,
  author = {Kulanov, Vladimir},
  title = {Reservoir Water Balance and Dam Safety Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25655680},
  url = {https://github.com/flakeman/hydrology-reservoir-balance}
}
```
