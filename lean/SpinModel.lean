module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import SpinScale
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! The three-spin model and the connected-component estimate. -/

@[expose] public section
noncomputable section

open scoped BigOperators
open Finset SimpleGraph Classical
namespace CliqueCounterexample

abbrev Spin := Option Bool

def weight : Spin → Spin → ℝ
  | none, none => 1
  | some b, some c => if b && c then 0 else eps
  | _, _ => 0

theorem weight_symm (a b : Spin) : weight a b = weight b a := by
  cases a <;> cases b <;> simp [weight, Bool.and_comm]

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
  | h x y => exact weight_nonneg _ _

theorem term_const_none {V : Type*} [Fintype V] (G : SimpleGraph V) :
    term G (fun _ => none) = 1 := by
  unfold term
  apply Finset.prod_eq_one
  intro e _
  induction e using Sym2.ind with
  | h x y => rfl

theorem term_const_false {V : Type*} [Fintype V] (G : SimpleGraph V) :
    term G (fun _ => some false) = eps ^ #G.edgeFinset := by
  unfold term
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h x y => rfl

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
  | h x y =>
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
        apply Finset.prod_le_prod
        · intro e _
          induction e using Sym2.ind with
          | h x y => exact weight_nonneg _ _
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

theorem ew_map {U V : Type*} (f : V → Spin) (g : U → V) (e : Sym2 U) :
    ew f (e.map g) = ew (f ∘ g) e := by
  induction e using Sym2.ind with
  | h x y => rfl

theorem term_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → Spin) :
    term G f = ∏ e : G.edgeSet, ew f e.val :=
  Finset.prod_subtype _ (fun _ => by simp) _

end CliqueCounterexample
