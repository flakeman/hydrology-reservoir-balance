import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Reservoir Water Balance & Dam Safety Library

An idiomatic Lean 4 / Mathlib4 formalization of **reservoir mass conservation**,
multi-step dam safety invariants, spillway overflow, and a spill counterexample over `ℝ`.

## Main Definitions
* `ReservoirParams`: Maximum safe capacity `sMax > 0`.
* `ReservoirState`: Valid storage certificate `s ∈ [0, sMax]`.
* `FluxStep`: One-step inflow and outflow fluxes `(inflow, outflow)`.
* `nextStorage`, `spillVolume`, `ScheduleValid`, `runSchedule`.

## Main Results
* `nextStorage_conservation`: Exact mass balance `S' - S = inflow - outflow`.
* `nextStorage_nonneg` / `nextStorage_le_sMax`: Single-step storage bounds.
* `nextStorage_idle`: Equal inflow and outflow keep storage constant.
* `nextStorage_rising` / `nextStorage_falling`: Direction of storage change.
* `spillVolume_nonneg`: Non-negative spillway excess `max 0 (S' - sMax)`.
* `schedule_safe`: Inductive safety along any valid finite flux schedule.
* `spill_counterexample`: Formal proof that ignoring the spill guard overflows `sMax`.
* `reservoir_balance_e2e`: End-to-end conservation, bounds, and zero-spill theorem.
-/

namespace Hydrology

/-- Reservoir capacity parameters over `ℝ`. -/
structure ReservoirParams where
  /-- Maximum safe storage volume (`sMax > 0`). -/
  sMax : ℝ
  hsMax : 0 < sMax

/-- Valid reservoir storage state `s ∈ [0, sMax]`. -/
structure ReservoirState (p : ReservoirParams) where
  s : ℝ
  hlo : 0 ≤ s
  hhi : s ≤ p.sMax

/-- One-step reservoir inflow and outflow fluxes. -/
structure FluxStep where
  inflow : ℝ
  outflow : ℝ
  hin : 0 ≤ inflow
  hout : 0 ≤ outflow

/-- One-step storage update: `S' = S + inflow - outflow`. -/
def nextStorage (s inflow outflow : ℝ) : ℝ :=
  s + inflow - outflow

/-- Excess spillway volume above safe capacity `sMax`. -/
def spillVolume (p : ReservoirParams) (sNext : ℝ) : ℝ :=
  max 0 (sNext - p.sMax)

/-- Validity of a finite flux schedule starting from storage `s`. -/
def ScheduleValid (p : ReservoirParams) : ℝ → List FluxStep → Prop
  | _, [] => True
  | s, f :: rest =>
      f.outflow ≤ s + f.inflow ∧
      s + f.inflow - f.outflow ≤ p.sMax ∧
      ScheduleValid p (nextStorage s f.inflow f.outflow) rest

/-- Final storage after executing a finite flux schedule. -/
def runSchedule : ℝ → List FluxStep → ℝ
  | s, [] => s
  | s, f :: rest => runSchedule (nextStorage s f.inflow f.outflow) rest

/-! ### Conservation & Monotonicity -/

/-- Exact mass balance: storage change equals net flux `inflow - outflow`. -/
theorem nextStorage_conservation (s inflow outflow : ℝ) :
    nextStorage s inflow outflow - s = inflow - outflow := by
  dsimp only [nextStorage]; ring

/-- Non-negative storage under the emptying guard. -/
theorem nextStorage_nonneg (s inflow outflow : ℝ) (h : outflow ≤ s + inflow) :
    0 ≤ nextStorage s inflow outflow := by
  dsimp only [nextStorage]; linarith

/-- Safe capacity bound under the spill guard. -/
theorem nextStorage_le_sMax (p : ReservoirParams) (s inflow outflow : ℝ)
    (h : s + inflow - outflow ≤ p.sMax) :
    nextStorage s inflow outflow ≤ p.sMax := by
  dsimp only [nextStorage]; linarith

/-- Balanced inflow and outflow keep storage constant. -/
theorem nextStorage_idle (s q : ℝ) : nextStorage s q q = s := by
  dsimp only [nextStorage]; ring

/-- Storage strictly rises when inflow exceeds outflow. -/
theorem nextStorage_rising (s inflow outflow : ℝ) (h : outflow < inflow) :
    s < nextStorage s inflow outflow := by
  dsimp only [nextStorage]; linarith

/-- Storage strictly falls when outflow exceeds inflow. -/
theorem nextStorage_falling (s inflow outflow : ℝ) (h : inflow < outflow) :
    nextStorage s inflow outflow < s := by
  dsimp only [nextStorage]; linarith

/-- Spillway excess volume is always non-negative. -/
theorem spillVolume_nonneg (p : ReservoirParams) (sNext : ℝ) :
    0 ≤ spillVolume p sNext :=
  le_max_left 0 _

/-! ### Multi-Step Safety & Counterexample -/

/-- **Inductive dam safety**: executing any valid finite flux schedule keeps
the final storage within `[0, sMax]`. -/
theorem schedule_safe (p : ReservoirParams) (s : ℝ) (sched : List FluxStep)
    (hlo : 0 ≤ s) (hhi : s ≤ p.sMax) (hvalid : ScheduleValid p s sched) :
    0 ≤ runSchedule s sched ∧ runSchedule s sched ≤ p.sMax := by
  induction sched generalizing s with
  | nil => exact ⟨hlo, hhi⟩
  | cons f rest ih =>
      rcases hvalid with ⟨hemp, hsp, hrest⟩
      exact ih (nextStorage s f.inflow f.outflow)
        (nextStorage_nonneg s f.inflow f.outflow hemp)
        (nextStorage_le_sMax p s f.inflow f.outflow hsp)
        hrest

/-- **Formal spill counterexample**: positive net inflow into a full reservoir
strictly exceeds safe capacity `sMax`. -/
theorem spill_counterexample (p : ReservoirParams) :
    ∃ inflow : ℝ, 0 < inflow ∧ p.sMax < nextStorage p.sMax inflow 0 := by
  refine ⟨1, by norm_num, ?_⟩
  dsimp only [nextStorage]; linarith

/-! ### End-to-End Theorem -/

/-- **End-to-end reservoir water-balance & dam safety theorem**:
combines exact mass conservation, `[0, sMax]` bounds, and zero spillway overflow. -/
theorem reservoir_balance_e2e (p : ReservoirParams) (st : ReservoirState p)
    (inflow outflow : ℝ)
    (hno_empty : outflow ≤ st.s + inflow)
    (hno_spill : st.s + inflow - outflow ≤ p.sMax) :
    nextStorage st.s inflow outflow - st.s = inflow - outflow ∧
    0 ≤ nextStorage st.s inflow outflow ∧
    nextStorage st.s inflow outflow ≤ p.sMax ∧
    spillVolume p (nextStorage st.s inflow outflow) = 0 := by
  have hle : nextStorage st.s inflow outflow ≤ p.sMax :=
    nextStorage_le_sMax p st.s inflow outflow hno_spill
  refine ⟨nextStorage_conservation st.s inflow outflow,
          nextStorage_nonneg st.s inflow outflow hno_empty,
          hle, ?_⟩
  dsimp only [spillVolume]
  exact max_eq_left (by linarith)

#print axioms reservoir_balance_e2e
#print axioms schedule_safe
#print axioms spill_counterexample

end Hydrology
