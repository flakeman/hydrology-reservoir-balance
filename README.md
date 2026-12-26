# Reservoir Water Balance and Dam Safety Bounds in Lean 4 (`Mathlib4`)

Machine-checked formalization over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`).

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Agriculture & Environment / Hydrology

## Verification
- `lake env lean HydrologyModel.lean` → **exit code `0`** (0 errors, 0 `sorry`, 0 `admit`).
- `#print axioms reservoir_balance_e2e` → `[propext, Classical.choice, Quot.sound]`.
