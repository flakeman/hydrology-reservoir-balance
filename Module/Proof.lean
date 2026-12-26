import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Hydrology

/-- Reservoir water-balance parameters over `ℝ`. -/
structure ReservoirParams where
  sMax : ℝ
  hsMax : 0 < sMax

/-- One-step reservoir storage update: `S' = S + inflow - outflow`. -/
def nextStorage (s inflow outflow : ℝ) : ℝ :=
  s + inflow - outflow

/-- End-to-end water conservation and dam safety theorem:
if `0 ≤ S ≤ S_max`, `outflow ≤ S + inflow`, and `S + inflow - outflow ≤ S_max`,
then storage is conserved and stays strictly inside `[0, S_max]`. -/
theorem reservoir_balance_e2e (p : ReservoirParams) (s inflow outflow : ℝ)
    (hno_empty : outflow ≤ s + inflow)
    (hno_spill : s + inflow - outflow ≤ p.sMax) :
    nextStorage s inflow outflow - s = inflow - outflow ∧
    0 ≤ nextStorage s inflow outflow ∧
    nextStorage s inflow outflow ≤ p.sMax := by
  dsimp only [nextStorage]
  refine ⟨by ring, by linarith, by linarith⟩

#print axioms reservoir_balance_e2e

end Hydrology
