module

public import SpinConnected

/-! Factorization over components and the theorem on arbitrary finite graphs. -/

@[expose] public section
noncomputable section

open scoped BigOperators
open Finset SimpleGraph Classical
namespace CliqueCounterexample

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


/-- Flattening the components needs no choice of representatives. -/
private def flatVertices {V : Type*} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c) ≃ V where
  toFun p := p.2.val
  invFun x := ⟨G.connectedComponentMk x, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨c, ⟨x, hx⟩⟩
    change G.connectedComponentMk x = c at hx
    subst c
    rfl
  right_inv _ := rfl

private def dropComponent {V : Type*} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet :=
  fun p => p.1.toSimpleGraph_hom.mapEdgeSet p.2

/-- An edge has a unique component, determined by either endpoint. -/
private def flatEdges {V : Type*} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) ≃ G.edgeSet := by
  refine Equiv.ofBijective (dropComponent G) ⟨?_, ?_⟩
  · rintro ⟨c, e⟩ ⟨d, f⟩ he
    have he' := congrArg Subtype.val he
    change Sym2.map (fun x : c => x.val) e.val =
      Sym2.map (fun y : d => y.val) f.val at he'
    have hmem : ∃ x : c, x ∈ e.val :=
      Sym2.inductionOn e.val (fun a b => ⟨a, Sym2.mem_mk_left a b⟩)
    obtain ⟨x, hx⟩ := hmem
    have hxd : x.val ∈ Sym2.map (fun y : d => y.val) f.val := by
      rw [← he']
      exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hxd
    have hc : G.connectedComponentMk x.val = c := x.property
    have hd : G.connectedComponentMk y.val = d := y.property
    have hcd : c = d := hc.symm.trans ((congrArg G.connectedComponentMk hy.symm).trans hd)
    subst d
    have hef : e = f := Subtype.ext (Sym2.map.injective Subtype.val_injective he')
    subst f
    rfl
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
      have ha : G.Adj x y := he
      let c := G.connectedComponentMk x
      have hy : y ∈ c.supp := c.mem_supp_of_adj_mem_supp (u := x) rfl ha
      let a : c := ⟨x, rfl⟩
      let b : c := ⟨y, hy⟩
      have hem : s(a,b) ∈ c.toSimpleGraph.edgeSet := ha
      exact ⟨⟨c, ⟨s(a,b), hem⟩⟩, rfl⟩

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
  apply Fintype.prod_equiv (flatEdges G)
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
  apply Fintype.prod_equiv (flatVertices G)
  rintro ⟨c, x⟩
  rw [component_degree]
  rfl

/-- The clique upper bound, with the published degree-dependent exponent,
for every finite simple graph, not just regular or connected ones. -/
theorem clique_maximizing {V : Type*} [Fintype V] (G : SimpleGraph V) : Z G ≤ rhs G := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [Z_components, rhs_components]
  exact Finset.prod_le_prod
    (fun c _ => (one_le_Z c.toSimpleGraph).trans' zero_le_one)
    (fun c _ => connected_bound c.toSimpleGraph c.connected_toSimpleGraph)

/-- These properties refute the conjectured converse of Theorem 1.14. -/
theorem counterexample :
    (∀ a b, 0 ≤ weight a b ∧ weight a b = weight b a) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), Z G ≤ rhs G) ∧
    (∃ a : Spin → ℝ, (∑ x, ∑ y, a x * weight x y * a y) < 0) :=
  ⟨fun a b => ⟨weight_nonneg a b, weight_symm a b⟩,
    fun _ _ G => clique_maximizing G, not_psd⟩

end CliqueCounterexample
