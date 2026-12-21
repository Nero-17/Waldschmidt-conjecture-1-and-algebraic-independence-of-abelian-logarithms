import Q484.FourierCut.Polynomial

namespace Q484.SingleCrystal
open Q484.FourierCut MvPolynomial
open scoped Classical
set_option maxHeartbeats 1200000

private theorem streamWordConst {d : ℕ} (v : Fin d → Fin d → ℂ)
    (l : List (Fin d)) :
    holoWordDeriv v l (fun _ => (1:ℂ)) =
      (fun _ => if l = [] then (1:ℂ) else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext z
    rw [holoWordDeriv,ih]
    simp

theorem streamInactiveJet {d : ℕ} {K σ : Type} [Field K] (τ : K →+* ℂ)
    (v : Fin d → Fin d → ℂ) (z : (Fin d → ℂ) → σ → ℂ)
    (k : Fin d → ℕ) (x : Fin d → ℂ) :
    τ (if k = 0 then 1 else 0) =
      holoMultiDeriv v k (conjugatePolynomial τ 1 z) x / ∏ j, ((k j).factorial : ℂ) := by
  have h : conjugatePolynomial τ 1 z = (fun _ => 1) := by
    funext a
    simp [conjugatePolynomial]
  rw [h,holoMultiDeriv,streamWordConst]
  have he : (List.ofFn fun i : Fin d => List.replicate (k i) i).flatten = [] ↔ k = 0 := by
    rw [← List.length_eq_zero_iff]
    simp [List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn,Finset.sum_eq_zero_iff_of_nonneg,funext_iff]
  by_cases hk : k = 0
  · simp [he,hk]
  · rw [if_neg hk,if_neg (mt he.mp hk),map_zero,zero_div]

#print axioms streamInactiveJet
end Q484.SingleCrystal
