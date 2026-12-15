import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed three-spin counterexample to the converse of Theorem 1.14 in
Sah–Sawhney–Stoner–Zhao, using inequality (1.2) on arbitrary finite simple graphs. -/

noncomputable section

open scoped BigOperators
open Finset SimpleGraph Classical
namespace CliqueCounterexample

abbrev Spin := Option Bool
def eps : ℝ := (1 / 2) ^ (24 : ℕ)

def weight : Spin → Spin → ℝ
  | none, none => 1
  | some b, some c => if b && c then 0 else eps
  | _, _ => 0

theorem weight_symm (a b : Spin) : weight a b = weight b a := by
  cases a <;> cases b <;> simp [weight, Bool.and_comm]

theorem eps_pos : 0 < eps := by unfold eps; positivity
theorem eps_le_one : eps ≤ 1 := by unfold eps; norm_num

theorem weight_nonneg (a b : Spin) : 0 ≤ weight a b := by
  cases a <;> cases b <;> simp [weight]
  split <;> simp [eps_pos.le]

def ew {V : Type*} (f : V → Spin) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => weight (f x) (f y), fun x y => weight_symm (f x) (f y)⟩

@[simp] theorem ew_mk {V : Type*} (f : V → Spin) (x y : V) :
    ew f s(x,y) = weight (f x) (f y) := rfl

def term {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → Spin) : ℝ :=
  ∏ e ∈ G.edgeFinset, ew f e

def Z {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ f : V → Spin, term G f

def cliqueZ (n : ℕ) : ℝ := Z (⊤ : SimpleGraph (Fin n))

theorem term_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → Spin) :
    0 ≤ term G f := by
  apply Finset.prod_nonneg
  intro e _
  induction e using Sym2.ind with
  | mk x y => exact weight_nonneg _ _

theorem term_const_none {V : Type*} [Fintype V] (G : SimpleGraph V) :
    term G (fun _ => none) = 1 := by
  unfold term
  apply Finset.prod_eq_one
  intro e _
  induction e using Sym2.ind with
  | mk x y => rfl

theorem term_const_false {V : Type*} [Fintype V] (G : SimpleGraph V) :
    term G (fun _ => some false) = eps ^ #G.edgeFinset := by
  unfold term
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro e _
  induction e using Sym2.ind with
  | mk x y => rfl

theorem one_le_Z {V : Type*} [Fintype V] (G : SimpleGraph V) : 1 ≤ Z G := by
  rw [← term_const_none G]
  exact Finset.single_le_sum (fun f _ => term_nonneg G f) (mem_univ _)

theorem one_add_le_Z {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 + eps ^ #G.edgeFinset ≤ Z G := by
  let f : V → Spin := fun _ => none
  let g : V → Spin := fun _ => some false
  have h : f ≠ g := fun h => by
    have := congrFun h (Classical.choice ‹Nonempty V›)
    contradiction
  calc
    _ = ∑ x ∈ {f, g}, term G x := by
      rw [Finset.sum_pair h]
      exact congrArg₂ (· + ·) (term_const_none G).symm (term_const_false G).symm
    _ ≤ Z G := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => term_nonneg G x)

theorem ew_le_eps_of_some {V : Type*} (f : V → Spin) (hf : ∀ x, f x ≠ none)
    (e : Sym2 V) : ew f e ≤ eps := by
  induction e using Sym2.ind with
  | mk x y =>
    cases hx : f x with
    | none => exact (hf x hx).elim
    | some a =>
      cases hy : f y with
      | none => exact (hf y hy).elim
      | some b =>
        simp only [ew_mk, hx, hy, weight]
        split <;> simp [eps_pos.le]

theorem same_class_of_nonzero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Spin) (hn : term G f ≠ 0) {x y : V} (hxy : G.Adj x y) :
    f x = none ↔ f y = none := by
  have he : s(x,y) ∈ G.edgeFinset := by simpa using hxy
  have hz : ew f s(x,y) ≠ 0 := fun hz => hn (Finset.prod_eq_zero he hz)
  cases hx : f x <;> cases hy : f y <;> simp_all [weight]

theorem same_class_reachable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Spin) (hn : term G f ≠ 0) {x y : V} (hxy : G.Reachable x y) :
    f x = none ↔ f y = none := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => rfl
  | cons h _ ih => exact (same_class_of_nonzero G f hn h).trans ih

theorem Z_upper {V : Type*} [Fintype V] (G : SimpleGraph V) (hc : G.Preconnected) :
    Z G ≤ 1 + (4 : ℝ) ^ (Fintype.card V) * eps ^ #G.edgeFinset := by
  let z : V → Spin := fun _ => none
  have ht (f : V → Spin) : term G f ≤ (if f = z then 1 else 0) + eps ^ #G.edgeFinset := by
    by_cases hz : f = z
    · subst f
      simp [z, term_const_none, pow_nonneg eps_pos.le]
    · simp only [hz, ite_false, zero_add]
      by_cases h0 : term G f = 0
      · rw [h0]; exact pow_nonneg eps_pos.le _
      · rw [← Finset.prod_const]
        apply Finset.prod_le_prod₀
        · intro e _
          induction e using Sym2.ind with
          | mk x y => exact weight_nonneg _ _
        · intro e _
          apply ew_le_eps_of_some
          intro x hx
          apply hz
          funext y
          exact (same_class_reachable G f h0 (hc x y)).mp hx
  calc
    Z G ≤ ∑ f : V → Spin, ((if f = z then 1 else 0) + eps ^ #G.edgeFinset) :=
      Finset.sum_le_sum fun f _ => ht f
    _ = 1 + (3 : ℝ) ^ (Fintype.card V) * eps ^ #G.edgeFinset := by
      rw [Finset.sum_add_distrib]
      simp [Nat.cast_pow]
    _ ≤ _ := by
      gcongr <;> first | exact pow_nonneg eps_pos.le _ | norm_num

theorem not_psd : ∃ a : Spin → ℝ, (∑ x, ∑ y, a x * weight x y * a y) < 0 := by
  let a : Spin → ℝ := fun
    | none => 0
    | some false => 1
    | some true => -1
  refine ⟨a, ?_⟩
  simp [Fintype.sum_option, weight, a, eps_pos]

set_option maxHeartbeats 600000 in
private theorem lower_root {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) (hk : 0 < k) :
    1 + x / (2 * k) ≤ (1 + x) ^ (1 / (k : ℝ)) := by
  have h : x / 2 ≤ Real.log (1 + x) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
    apply (le_div_iff₀ (by positivity : 0 < x + 2)).2
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have h' : x / (2 * k) ≤ Real.log (1 + x) / k := by
    calc
      x / (2 * k) = (x / 2) / k := (div_div x 2 (k : ℝ)).symm
      _ ≤ _ := div_le_div_of_nonneg_right h hkr.le
  calc
    _ ≤ 1 + Real.log (1 + x) / k := add_le_add_right h' 1
    _ ≤ Real.exp (Real.log (1 + x) / k) := by
      simpa only [add_comm] using Real.add_one_le_exp (Real.log (1 + x) / k)
    _ = _ := by rw [Real.rpow_def_of_pos (by positivity), mul_one_div]

private theorem scale_gap (n k m e : ℕ) (hk : k ≤ n) (hk0 : 0 < k) (hb : 3 * n + 1 + 24 * e ≤ 24 * m) :
    (4 : ℝ)^n * eps^m ≤ eps^e / (2 * k) := by
  have hK : (2 : ℝ) * k ≤ (2 : ℝ)^(n+1) := by
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast (hk.trans (Nat.lt_two_pow_self (n := n)).le)
  have hp : 0 < (2 : ℝ) * k := by positivity
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ ((4 : ℝ)^n * eps^m) * (2 : ℝ)^(n+1) :=
      mul_le_mul_of_nonneg_left hK (by positivity [eps_pos])
    _ = (2 : ℝ)^(3*n+1) * (1/2 : ℝ)^(24*m) := by
      have h4 : (4 : ℝ)^n = (2 : ℝ)^(2*n) := by rw [pow_mul]; norm_num
      have hm : eps^m = (1/2 : ℝ)^(24*m) := by rw [eps, pow_mul]
      rw [h4, hm, mul_right_comm, ← pow_add, show 2*n+(n+1)=3*n+1 by omega]
    _ ≤ (2 : ℝ)^(3*n+1) * (1/2 : ℝ)^(3*n+1+24*e) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) (by positivity)
    _ = eps^e := by
      have hm : eps^e = (1/2 : ℝ)^(24*e) := by rw [eps, pow_mul]
      rw [hm, pow_add (1/2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num

private theorem cliqueZ_lower (k : ℕ) (hk : 0 < k) :
    1 + eps^(k.choose 2) ≤ cliqueZ k := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h := one_add_le_Z (⊤ : SimpleGraph (Fin k))
  have h' := card_edgeFinset_top_eq_card_choose_two (V := Fin k)
  simp only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] at h' h
  rw [h'] at h
  exact h

abbrev rhs {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∏ v : V, (cliqueZ (G.degree v + 1)) ^ (1 / ((G.degree v + 1 : ℕ) : ℝ))

private theorem rhs_factor_ge_one (d : ℕ) :
    1 ≤ cliqueZ (d + 1) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
  have h := one_le_Z (⊤ : SimpleGraph (Fin (d + 1)))
  change 1 ≤ cliqueZ (d + 1) at h
  simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) h (by positivity : 0 ≤ 1 / ((d + 1 : ℕ) : ℝ))

private theorem ew_map {U V : Type*} (f : V → Spin) (g : U → V) (e : Sym2 U) :
    ew f (e.map g) = ew (f ∘ g) e := by
  induction e using Sym2.ind with
  | mk x y => rfl

private theorem term_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → Spin) :
    term G f = ∏ e : G.edgeSet, ew f e.val :=
  Finset.prod_subtype _ (fun _ => by simp) _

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

private theorem connected_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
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
    unfold rhs
    simp_rw [hd]
    rw [Finset.prod_const, card_univ]
    change cliqueZ n ≤ (cliqueZ n ^ (1 / (n : ℝ))) ^ n
    have hp : 0 ≤ cliqueZ n := le_trans zero_le_one (one_le_Z (⊤ : SimpleGraph (Fin n)))
    rw [← Real.rpow_mul_natCast hp, one_div,
      inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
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
  have hchoose : (e : ℝ) = (d : ℝ) * (d + 1) / 2 := by
    simp [e, k, Nat.cast_choose_two]; ring
  have hb : 3 * n + 1 + 24 * e ≤ 24 * m := by
    have hn : d + 2 ≤ n := by omega
    have hn3 : 3 ≤ n := by omega
    have hs : (n : ℝ) * d ≤ 2 * m := by exact_mod_cast hsum
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hnR : (d : ℝ) + 2 ≤ n := by exact_mod_cast hn
    have h3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have h : (3 : ℝ) * n + 1 + 24 * e ≤ 24 * m := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hdR) (sub_nonneg.mpr hnR)]
    exact_mod_cast h
  have hk : 0 < k := by omega
  calc
    Z G ≤ 1 + (4 : ℝ)^n * eps^m := Z_upper G hc.preconnected
    _ ≤ 1 + eps^e / (2 * k) := add_le_add_right (scale_gap n k m e (by omega) hk hb) 1
    _ ≤ (1 + eps^e) ^ (1 / (k : ℝ)) :=
      lower_root (by positivity [eps_pos]) (pow_le_one₀ eps_pos.le eps_le_one) k hk
    _ ≤ cliqueZ k ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity [eps_pos]) (cliqueZ_lower k hk) (by positivity)
    _ ≤ rhs G := by
      let f (a : V) := cliqueZ (G.degree a + 1) ^ (1 / ((G.degree a + 1 : ℕ) : ℝ))
      change f v ≤ ∏ a, f a
      have hpos (a : V) : 1 ≤ f a := rhs_factor_ge_one (G.degree a)
      have hp := Finset.prod_mono_set_of_one_le₀ hpos (Finset.subset_univ ({v} : Finset V))
      simpa only [Finset.prod_singleton] using hp

private def restrictEquiv {V : Type*} (G : SimpleGraph V) :
    (V → Spin) ≃ (∀ c : G.ConnectedComponent, c → Spin) where
  toFun f _ x := f x.val
  invFun f x := f (G.connectedComponentMk x) ⟨x, rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext c x
    obtain ⟨x, hx⟩ := x
    change G.connectedComponentMk x = c at hx
    subst c
    rfl

private theorem Z_components {V : Type*} [Fintype V] (G : SimpleGraph V) :
    let _ := Fintype.ofFinite G.ConnectedComponent
    Z G = ∏ c : G.ConnectedComponent, Z c.toSimpleGraph := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  change Z G = ∏ c : G.ConnectedComponent, Z c.toSimpleGraph
  let _ (c : G.ConnectedComponent) : DecidableEq c := fun a b => Classical.propDecidable (a = b)
  unfold Z
  rw [Fintype.prod_sum (κ := fun c : G.ConnectedComponent => c → Spin)
    (fun c f => term c.toSimpleGraph f)]
  apply Fintype.sum_equiv (restrictEquiv G)
  intro f
  simp only [term_edges]
  rw [← Fintype.prod_sigma']
  symm
  apply Fintype.prod_equiv G.edgeSetEquivSigmaConnectedComponent.symm
  rintro ⟨c, a⟩
  change ew (f ∘ Subtype.val) a.val = ew f (a.val.map Subtype.val)
  exact (ew_map f Subtype.val a.val).symm

private theorem component_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) (x : c) : c.toSimpleGraph.degree x = G.degree x.val := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact {
    toFun := fun y => ⟨y.val.val, y.prop⟩
    invFun := fun y => ⟨⟨y.val, c.mem_supp_of_adj_mem_supp x.prop y.prop⟩, y.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem rhs_components {V : Type*} [Fintype V] (G : SimpleGraph V) :
    let _ := Fintype.ofFinite G.ConnectedComponent
    rhs G = ∏ c : G.ConnectedComponent, rhs c.toSimpleGraph := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  change rhs G = ∏ c : G.ConnectedComponent, rhs c.toSimpleGraph
  unfold rhs
  rw [← Fintype.prod_sigma']
  symm
  apply Fintype.prod_equiv G.verticesEquivSigmaConnectedComponent.symm
  rintro ⟨c, x⟩
  rw [component_degree]
  rfl

/-- The clique upper bound, with the published degree-dependent exponent,
for every finite simple graph, not just regular or connected ones. -/
theorem clique_maximizing {V : Type*} [Fintype V] (G : SimpleGraph V) : Z G ≤ rhs G := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [Z_components, rhs_components]
  exact Finset.prod_le_prod₀
    (fun c _ => (one_le_Z c.toSimpleGraph).trans' zero_le_one)
    (fun c _ => connected_bound c.toSimpleGraph c.connected_toSimpleGraph)

/-- These properties refute the conjectured converse of Theorem 1.14. -/
theorem counterexample :
    (∀ a b, 0 ≤ weight a b ∧ weight a b = weight b a) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), Z G ≤ rhs G) ∧
    (∃ a : Spin → ℝ, (∑ x, ∑ y, a x * weight x y * a y) < 0) :=
  ⟨fun a b => ⟨weight_nonneg a b, weight_symm a b⟩,
    fun _ _ G => clique_maximizing G, not_psd⟩

#print axioms CliqueCounterexample.counterexample

end CliqueCounterexample
