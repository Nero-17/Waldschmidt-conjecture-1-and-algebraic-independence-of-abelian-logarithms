import Q484.Crystal.ExceptionFourPolarProduct
import Q484.Crystal.ExceptionFourLeakEdge
namespace Q484.Crystal
open MvPolynomial
variable {σ K : Type} [Field K] {t j : ℕ}
local notation "R" => MvPolynomial σ K

/- The same two readouts realize the prescribed diagonal and control every pairing. -/
set_option maxHeartbeats 900000 in
theorem fourNeroLeak
    (x y : σ) (hy : y ≠ x)
    (P Q : Fin (t-j) → Fin 4 → K × K)
    (det : ∀ i, (exceptionFourMatrix (P i) (Q i)).det ≠ 0)
    (C : Fin (t-j) → R)
    (hc : ∀ i, C i ∈ Submodule.span K {z : R | ∃ a b : ℕ, a+b=3 ∧ X x^a*X y^b=z})
    : ∃ r s : Fin (t-j) → Fin 5 → K,
      (∀ i a b, fourPolarBlock (P i) (Q i) (r i) (s i) a b
        (fun _ => (![X x,X y] : Fin 2 → R)) = C i * (a * X x + b * X y)) ∧
      ∀ (h : ℕ) (γ β : Type) [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]
        (p : ((Fin h × Fin 2) ⊕ γ) ≃ ((Fin (t-j) × Fin 4) ⊕ β))
        (G : (β → Fin 2) → R),
      ∀ a b : σ, a ≠ x → b ≠ x →
      ∃ A : (((Fin h × Fin 2) ⊕ γ) → Fin 2) → R,
      (∀ z : ((Fin h × Fin 2) ⊕ γ) → Fin 2 → R,
        (∑ w, A w * ∏ l, z l (w l)) =
        (∑ d, G d * ∏ k, z (p.symm (.inr k)) (d k)) *
          ∏ i : Fin (t-j), fourPolarBlock (P i) (Q i) (r i) (s i) (X a) (X b)
            (fun l => z (p.symm (.inl (i,l))))) ∧
      (X a * X x + X b * X y) ^ (t - min t (j+h)) ∣
        ∑ w, A w * ((∏ e : Fin h, (fourEdgeEps (w (.inl (e,0))) (w (.inl (e,1))) : R)) *
          ∏ l : γ, (![X x,X y] : Fin 2 → R) (w (.inr l))) := by
  let u : Fin 2 → R := ![X x,X y]
  let v : Fin 2 → R := ![0,1]
  choose r s hs using fun i => fourPolarPair (P i) (Q i) (det i) u (C i) (hc i)
  refine ⟨r,s,hs,?_⟩
  intro h γ β _ _ _ _ p G a b ha hb
  let F := fun i => fourPolarBlock (P i) (Q i) (r i) (s i) (X a : R) (X b)
  obtain ⟨A,hA⟩ := fourPolarProduct p F
    (fun i => fourPolarBlockTensor (P i) (Q i) (r i) (s i) (X a) (X b)) G
  refine ⟨A,hA,?_⟩
  have diag (i : Fin (t-j)) : X a * X x + X b * X y ∣ F i (fun _ => u) := by
    unfold F
    rw [hs i]
    exact dvd_mul_left _ _
  exact fourLeak_contraction p a b x y ha hb hy u v rfl rfl rfl F diag A
    (fun δ => ∑ d, G d * ∏ k, fourEdgeEntry u v δ (p.symm (.inr k)) (d k))
    (fun δ => hA (fourEdgeEntry u v δ))

#print axioms fourNeroLeak
end Q484.Crystal


