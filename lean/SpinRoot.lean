module

public import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-! Only this module uses the intermediate value theorem. -/

@[expose] public section
noncomputable section

namespace CliqueCounterexample

theorem root_exists (z : ℝ) (h : 1 ≤ z) (d : ℕ) :
    ∃ r : ℝ, 1 ≤ r ∧ r^(d+1) = z := by
  have hpow : Continuous (fun x : ℝ => x^(d+1)) := continuous_pow _
  have hy : z ∈ Set.Icc ((1:ℝ)^(d+1)) (z^(d+1)) :=
    ⟨by simpa only [one_pow] using h, le_self_pow₀ h (Nat.succ_ne_zero d)⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc h hpow.continuousOn hy
  exact ⟨r, hr.1, he⟩

end CliqueCounterexample
