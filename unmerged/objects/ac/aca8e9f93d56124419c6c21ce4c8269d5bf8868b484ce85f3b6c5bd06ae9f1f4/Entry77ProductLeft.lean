import Q484.MixedFull.ProductJet
import Q484.SignedFull.SinglePair

namespace Q484.Katz
open Q484.Tensor Q484.Mixed Q484.Smooth Q484.Local Q484.Arch Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Crystal Q484.CompareFull MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
set_option Elab.async false

theorem entry77ProductLeft {F G W β : Type} [Field F] [DecidableEq G]
    {d J k r : ℕ} {K : W → Type} [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    (σ : ∀ v, F →+* K v) (pt : ∀ v, MarkParam (Fin 2) Empty → K v)
    (a : Fin k × β → BoundedFrequency d r → G → (Fin d → ℕ) → F)
    (q : W → Fin k × β → BoundedFrequency d r → G → (Fin d → ℕ) →
      MvPolynomial (MarkParam (Fin 2) Empty) F)
    (π : W → Equiv.Perm G) {H ε : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ H)
    (ha : ∀ v t u y j, (∑ i, j i) ≤ J → ‖σ v (a t u y j)‖ ≤ H)
    (hq : ∀ v t u y j, (∑ i, j i) ≤ J →
      ‖σ v (a t u y j) - eval (pt v) (MvPolynomial.map (σ v) (q v t u (π v y) j))‖ ≤ ε) :
    let left₀ := fun t u => productJet J (a t u)
    let left := fun v t u => waveShear (productPerm d J (π v)) (productJet J (q v t u))
    (∀ v t u i j, ‖σ v (left₀ t u i j)‖ ≤ H) ∧
    (∀ v t u i j, localPair H ε (σ v (left₀ t u i j))
      (eval (pt v) (MvPolynomial.map (σ v) (left v t u i j)))) := by
  intro left₀ left
  have hraw (v t u i j) : ‖σ v (left₀ t u i j)‖ ≤ H := by
    simp only [left₀, productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    by_cases h : i.2 = (1 : Equiv.Perm G) j.2 ∧ j.1.val ≤ i.1.val
    · rw [if_pos h]
      apply ha
      refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
      exact (Nat.le_succ _).trans i.1.property
    · rw [if_neg h, map_zero, norm_zero]
      exact hε.trans hle
  refine ⟨hraw, ?_⟩
  intro v t u i j
  have err : ‖σ v (left₀ t u i j) - eval (pt v) (MvPolynomial.map (σ v) (left v t u i j))‖ ≤ ε :=
    productJet_close (J := J) (a t u) (q v t u) (π v) (σ v) (pt v) ∅ hε
      (fun y _ => hq v t u y) i (by simp) j
  refine ⟨hraw v t u i j, ?_, err⟩
  have aux (x y : K v) (hx : ‖x‖ ≤ H) (he : ‖x-y‖ ≤ ε) : ‖y‖ ≤ H := by
    rw [← sub_sub_cancel x y, sub_eq_add_neg x (x-y)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
    rw [norm_neg]
    exact he.trans hle
  exact aux _ _ (hraw v t u i j) err

#print axioms entry77ProductLeft
end Q484.Katz
