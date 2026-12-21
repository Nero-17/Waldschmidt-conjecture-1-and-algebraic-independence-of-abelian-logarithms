import JQShiftAll
import JSShiftRisk
import JSShiftFixed

namespace Q484.Main
open Finset

/-- The cutoff is chosen from the exponents alone. All coefficient
certificates are evaluated at the ordered sample selected in line 920. -/
theorem shift_marked_cost
    {Row Grid Inc F I Place X : Type} [Fintype Row] [Fintype Grid] [Fintype Inc]
    [Fintype F] [Fintype I] [Nonempty Grid] [DecidableEq Row] [DecidableEq Grid]
    [Fintype Place] {n : ℕ} (v : Row ≃ (Fin (n+1) → Grid))
    (i : F → Fin (n+1)) (j : I → Fin (n+1))
    (L c M P N g C H : ℕ) (hg : 0 < g) (size : Fintype.card Grid = N^(2*g))
    (bad : Inc → Finset (Fin L → Row))
    (inc : (∑ t, (bad t).card) * N^2 ≤
      (n+1) * L.choose (g+1) * C * Fintype.card (Fin L → Row))
    (B : F → Finset Grid) (D : I → Finset Grid)
    (hb : ∀ t, (B t).card ≤ M) (hd : ∀ t, (D t).card ≤ P)
    (a b ε J : ℝ) (hN : (3:ℝ) ≤ N)
    (geom : (((n+1 : ℕ) : ℝ) * C * (L : ℝ) ^ (g + 1) + (L : ℝ) ^ 2) * 3 < (N : ℝ)^2)
    (tf : (Fintype.card F : ℝ) ≤ (N:ℝ)^a)
    (ti : (Fintype.card I : ℝ) ≤ (N:ℝ)^b)
    (finite : M*N^2 ≤ H*Fintype.card Grid)
    (infinite : (P:ℝ)/Fintype.card Grid ≤ J*(N:ℝ)^(-ε))
    (lf : (L:ℝ)*H ≤ (N:ℝ)) (li : (L:ℝ)*J ≤ (N:ℝ)^(ε/2))
    (cf : a+1 < 1*(c:ℝ)) (ci : b+1 < ε/2*(c:ℝ))
    (weight : Place → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (adj det aux : (Fin L → Row) → Finset (Fin L) → Place → ℝ)
    (proximity : (Fin L → Row) → X → Place → Fin L → ℝ)
    (A E U : ℝ)
    (cert : ∀ s, (∀ t, s ∉ bad t) → Function.Injective s →
      ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      (∀ w, 0 ≤ adj s t w ∧ 0 ≤ det s t w ∧ 0 ≤ aux s t w) ∧
      (∑ w, weight w * adj s t w) ≤ A ∧ (∑ w, weight w * det s t w) ≤ E ∧
      (∑ w, weight w * aux s t w) ≤ U ∧
      ∀ x w, ∃ k ∈ t, proximity s x w k ≤ adj s t w + det s t w + aux s t w) :
    ∃ s : Fin L → Row, (∀ t, s ∉ bad t) ∧ Function.Injective s ∧
      (∀ t, (univ.filter (fun k => v (s k) (i t) ∈ B t)).card < c) ∧
      (∀ t, (univ.filter (fun k => v (s k) (j t) ∈ D t)).card < c) ∧
      ∃ cost : Place → ℝ, (∑ w, weight w * cost w) ≤
        (L.choose (g+1) : ℝ) * (A+E+U) ∧
      ∀ x w, (univ.filter (fun k => cost w < proximity s x w k)).card ≤ g := by
  have hf := shift_bound_risk (Fintype.card F) L M (Fintype.card Grid) N a H 1 c hN tf
    (shift_finite_ratio N M _ H hN Fintype.card_pos finite) (by simpa using lf) cf
  have hi := shift_bound_risk (Fintype.card I) L P (Fintype.card Grid) N b J (ε/2) c
    hN ti (by simpa only [add_halves] using infinite) li ci
  obtain ⟨s, hs, inj, left, right⟩ := marked_block_simultaneous v i j L c c M P N g C
    hg size bad inc B D hb hd geom hf hi
  refine ⟨s, hs, inj, left, right, ?_⟩
  simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
    shift_fixed_cost g univ weight hw (adj s) (det s) (aux s) (proximity s)
      A E U (cert s hs inj)
end Q484.Main
#print axioms Q484.Main.shift_marked_cost
