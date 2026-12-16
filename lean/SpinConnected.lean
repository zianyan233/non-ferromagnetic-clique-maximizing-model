module

public import SpinRoot
public import SpinModel
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SimpRw
import Lean.Elab.Tactic.Omega

/-! A single root factor at a minimum-degree vertex absorbs the perturbation. -/

@[expose] public section
noncomputable section

open scoped BigOperators
open Finset SimpleGraph Classical
namespace CliqueCounterexample

private theorem cliqueZ_lower (k : ℕ) (hk : 0 < k) :
    1 + eps^(k.choose 2) ≤ cliqueZ k := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h := one_add_le_Z (⊤ : SimpleGraph (Fin k))
  have h' := card_edgeFinset_top_eq_card_choose_two (V := Fin k)
  simp only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] at h' h
  rw [h'] at h
  exact h

/-- A reference clique has partition function at least one, so it has
a unique nonnegative root of order d+1. -/
theorem clique_root_exists (d : ℕ) :
    ∃ r : ℝ, 1 ≤ r ∧ r^(d+1) = cliqueZ (d+1) :=
  root_exists _ (one_le_Z (⊤ : SimpleGraph (Fin (d+1)))) d

def cliqueRoot (d : ℕ) : ℝ := Classical.choose (clique_root_exists d)

theorem cliqueRoot_spec (d : ℕ) : 1 ≤ cliqueRoot d ∧ cliqueRoot d ^ (d+1) = cliqueZ (d+1) :=
  Classical.choose_spec (clique_root_exists d)

theorem cliqueRoot_unique (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (he : r^(d+1) = cliqueZ (d+1)) :
    r = cliqueRoot d := by
  have hp : 0 ≤ cliqueRoot d := zero_le_one.trans (cliqueRoot_spec d).1
  have h := he.trans (cliqueRoot_spec d).2.symm
  exact le_antisymm ((pow_le_pow_iff_left₀ hr hp (Nat.succ_ne_zero d)).mp h.le)
    ((pow_le_pow_iff_left₀ hp hr (Nat.succ_ne_zero d)).mp h.ge)

abbrev rhs {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∏ v : V, cliqueRoot (G.degree v)

private theorem lower_root {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ)
    (hz : 1 + x ≤ cliqueZ (d+1)) :
    1 + x / (2 * ((d+1 : ℕ) : ℝ)) ≤ cliqueRoot d := by
  let y : ℝ := x / (2 * ((d+1 : ℕ) : ℝ))
  have hy : 0 ≤ y := by unfold y; positivity
  have he : 2 * ((d+1 : ℕ) : ℝ) * y = x := mul_div_cancel₀ x (by positivity)
  have hp : 0 ≤ cliqueRoot d := zero_le_one.trans (cliqueRoot_spec d).1
  change 1 + y ≤ cliqueRoot d
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 1+y) hp (Nat.succ_ne_zero d)).mp
  rw [(cliqueRoot_spec d).2]
  exact (small_power y hy (d+1) (he.le.trans hx1)).trans (by rw [he]; exact hz)

private theorem Z_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H) : Z G = Z H := by
  let e := i.toEquiv
  unfold Z
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Spin))
  intro f
  simp only [term_edges]
  apply Fintype.prod_equiv i.mapEdgeSet
  rintro ⟨a, ha⟩
  change ew f a = ew ((e.arrowCongr (Equiv.refl Spin)) f) (a.map e)
  rw [ew_map]
  congr 1
  funext x
  simp

private theorem Z_top {V : Type*} [Fintype V] :
    Z (⊤ : SimpleGraph V) = cliqueZ (Fintype.card V) := by
  let i : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    ⟨Fintype.equivFin V, by intro x y; simp⟩
  exact Z_iso i

theorem connected_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) : Z G ≤ rhs G := by
  let _ : Nonempty V := hc.nonempty
  let n := Fintype.card V
  by_cases ht : G = ⊤
  · have hZ : Z G = cliqueZ n := by rw [ht]; exact Z_top
    rw [hZ]
    have hn : 0 < n := Fintype.card_pos
    have hd (v : V) : G.degree v + 1 = n := by
      have hu : G.IsUniversal v := by rw [ht]; exact fun _ h => h
      have he := (G.degree_eq_card_sub_one v).mpr hu
      rw [he, Nat.sub_add_cancel hn]
    have hd' (v : V) : G.degree v = n - 1 := by
      have hv := hd v
      omega
    unfold rhs
    simp_rw [hd']
    rw [Finset.prod_const, card_univ]
    change cliqueZ n ≤ (cliqueRoot (n-1)) ^ n
    have he := (cliqueRoot_spec (n-1)).2
    rw [Nat.sub_add_cancel hn] at he
    exact he.ge
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image univ (fun v => G.degree v) univ_nonempty
  let d := G.degree v
  let m := #G.edgeFinset
  let k := d+1
  let e := k.choose 2
  have hsmall : d < n - 1 := by
    by_contra! hh
    apply ht
    ext a b
    have ha : G.IsUniversal a := (G.degree_eq_card_sub_one a).mp (by
      have ha₁ := hv a (mem_univ a)
      have ha₂ := G.degree_lt_card_verts a
      omega)
    exact ⟨fun h => h.ne, fun h => ha h⟩
  have hd : 0 < d := by
    obtain ⟨w, hw⟩ : ∃ w : V, v ≠ w := by
      by_contra! hz
      have hs : ∀ a : V, a = v := fun a => (hz a).symm
      have hn : n ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => (hs a).trans (hs b).symm⟩
      omega
    exact (hc.preconnected v w).degree_pos_left hw
  have hsum : n * d ≤ 2 * m := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← show (∑ _ : V, d) = n * d by simp [n]]
    exact Finset.sum_le_sum hv
  have hb : 3 * n + 1 + 24 * e ≤ 24 * m := gap_ineq n d m hd (by omega) hsum
  have hk : 0 < k := by omega
  calc
    Z G ≤ 1 + (4 : ℝ)^n * eps^m := Z_upper G hc.preconnected
    _ ≤ 1 + eps^e / (2 * k) := add_le_add le_rfl (scale_gap n k m e (by omega) hk hb)
    _ ≤ cliqueRoot d := lower_root (pow_nonneg eps_pos.le e)
      (pow_le_one₀ eps_pos.le eps_le_one) d (cliqueZ_lower k hk)
    _ ≤ rhs G := by
      let f (a : V) := cliqueRoot (G.degree a)
      change f v ≤ ∏ a, f a
      have hpos (a : V) : 1 ≤ f a := (cliqueRoot_spec (G.degree a)).1
      have hp := Finset.prod_mono_set_of_one_le hpos (Finset.subset_univ ({v} : Finset V))
      simpa only [Finset.prod_singleton] using hp

end CliqueCounterexample
