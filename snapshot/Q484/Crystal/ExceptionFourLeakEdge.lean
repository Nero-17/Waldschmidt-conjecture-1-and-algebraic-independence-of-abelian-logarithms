import Q484.Crystal.ExceptionFourLeak
import Q484.Crystal.ExceptionFourEdgeExpansion

namespace Q484.Crystal
open MvPolynomial

variable {σ K β γ : Type} [Field K] {t j h : ℕ}
local notation "R" => MvPolynomial σ K

theorem fourLeak_single (a b x y : σ) (ha : a ≠ x) (hb : b ≠ x) (hy : y ≠ x)
    (r h : ℕ) (P : R) (hd : (X a * X x + X b * X y) ^ r ∣ X x ^ h * P) :
    (X a * X x + X b * X y) ^ r ∣ P := by
  simpa only [Finset.prod_singleton, fourLeakForm] using
    (fourLeak_global ({()} : Finset Unit) (fun _ => a) (fun _ => b) (fun _ => x) (fun _ => y)
      (fun _ _ => ha) (fun _ _ => hb) (fun _ _ => hy) (fun _ => r) (fun _ => h)
      P (by simpa only [Finset.prod_singleton, fourLeakForm] using hd))

set_option maxHeartbeats 900000 in
theorem fourLeak_contraction [Fintype γ] [DecidableEq γ]
    (p : ((Fin h × Fin 2) ⊕ γ) ≃ ((Fin (t-j) × Fin 4) ⊕ β))
    (a b x y : σ) (ha : a ≠ x) (hb : b ≠ x) (hy : y ≠ x)
    (u v : Fin 2 → R) (u₀ : u 0 = X x) (v₁ : v 1 = 1) (v₀ : v 0 = 0)
    (F : Fin (t-j) → (Fin 4 → Fin 2 → R) → R)
    (diag : ∀ i, (X a * X x + X b * X y) ∣ F i (fun _ => u))
    (A : (((Fin h × Fin 2) ⊕ γ) → Fin 2) → R)
    (c : (Fin h → Fin 2) → R)
    (eval : ∀ δ : Fin h → Fin 2,
      (∑ z, A z * ∏ w, fourEdgeEntry u v δ w (z w)) =
        c δ * ∏ i : Fin (t-j), F i (fun r => fourEdgeEntry u v δ (p.symm (.inl (i,r))))) :
    (X a * X x + X b * X y) ^ (t - min t (j+h)) ∣
      ∑ z, A z * ((∏ e : Fin h, (fourEdgeEps (z (.inl (e,0))) (z (.inl (e,1))) : R)) *
        ∏ w : γ, u (z (.inr w))) := by
  apply fourLeak_single a b x y ha hb hy _ h
  have hd := fourEdgeContraction p u v _ F diag A c eval
  simpa only [u₀,v₁,v₀,mul_one,zero_mul,sub_zero] using hd

#print axioms fourLeak_contraction
end Q484.Crystal
