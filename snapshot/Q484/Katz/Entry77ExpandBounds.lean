import Q484.Katz.Entry77RowCut
import Q484.HeightComplex.GridNodeMass
namespace Q484.Katz
open Q484.HeightGrid Q484.Signed.Direct Q484.Smooth MvPolynomial
variable {F V W T X Ξ S : Type} [Field F] [CharZero F]

theorem entry77ExpandBounds (τ : F →ₐ[ℚ] ℂ) (s : Finset T) (c : T → F)
    (words : T → List W) (P : W → MvPolynomial V F)
    {r d : ℕ} {M H : ℝ} (hm : 1 ≤ M) (hh : 0 ≤ H)
    (hp : ∀ w, (P w).totalDegree ≤ d ∧ nodeMass τ 1 (P w) ≤ M)
    (hc : ∀ t ∈ s, ‖τ (c t)‖ ≤ H) (hl : ∀ t ∈ s, (words t).length ≤ r) :
    (entry77Expand s (C ∘ c) words P).totalDegree ≤ r*d ∧
    nodeMass τ 1 (entry77Expand s (C ∘ c) words P) ≤ (s.card:ℝ)*(H*M^r) := by
  have h (l : List W) : (l.map P).prod.totalDegree ≤ l.length*d ∧
      nodeMass τ 1 (l.map P).prod ≤ M^l.length := by
    induction l with
    | nil => simp [nodeMass]
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ',Nat.add_mul,one_mul,add_comm]
      exact ⟨(totalDegree_mul _ _).trans (add_le_add (hp a).1 ih.1),
        (gridNodeMul _ _ _).trans (mul_le_mul (hp a).2 ih.2 (nodeMass_pos₀ _ _ _) (zero_le_one.trans hm))⟩
  unfold entry77Expand
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [Function.comp_apply,totalDegree_C,zero_add]
    exact (h _).1.trans (Nat.mul_le_mul_right d (hl t ht))
  · rw [gridNodeSimplex,map_sum]
    refine (simplexMass_sum _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← gridNodeSimplex,Function.comp_apply]
    exact (gridNodeMul _ _ _).trans (mul_le_mul ((gridNodeConst _ _).trans (hc t ht))
      ((h _).2.trans (pow_le_pow_right₀ hm (hl t ht))) (nodeMass_pos₀ _ _ _) hh)

theorem entry77ExpandRows [Fintype X] (s : Finset T)
    (c : S → Ξ → X → X → T → F) (words : S → Ξ → X → X → T → List W)
    (P : W → MvPolynomial V F) (polyL : S → Ξ → Matrix X X (MvPolynomial V F))
    {r d : ℕ} {M H : ℝ} (hm : 1 ≤ M) (hh : 0 ≤ H)
    (hp : ∀ (τ : F →ₐ[ℚ] ℂ) w, (P w).totalDegree ≤ d ∧ nodeMass τ 1 (P w) ≤ M)
    (hc : ∀ v (τ : F →ₐ[ℚ] ℂ) z i j t, t ∈ s → ‖τ (c v z i j t)‖ ≤ H)
    (hl : ∀ v z i j t, t ∈ s → (words v z i j t).length ≤ r)
    (he : ∀ v z i j, polyL v z i j = entry77Expand s (C ∘ c v z i j) (words v z i j) P)
    (emb : F →ₐ[ℚ] ℂ) :
    (∀ v z i j, (polyL v z i j).totalDegree ≤ r*d) ∧
    ∀ v (τ : F →ₐ[ℚ] ℂ) z i, ∑ j, nodeMass τ 1 (polyL v z i j) ≤
      (Fintype.card X:ℝ)*((s.card:ℝ)*(H*M^r)) := by
  constructor
  · intro v z i j
    rw [he]
    exact (entry77ExpandBounds emb s _ _ P hm hh (hp emb) (hc v emb z i j) (hl v z i j)).1
  · intro v τ z i
    calc
      _ ≤ ∑ _j : X, (s.card:ℝ)*(H*M^r) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [he]
        exact (entry77ExpandBounds τ s _ _ P hm hh (hp τ) (hc v τ z i j) (hl v z i j)).2
      _ = _ := by simp
#print axioms entry77ExpandRows
end Q484.Katz

