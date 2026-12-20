import Q484.Unnumbered.RectPrice
import Q484.Tensor.Separation

namespace Q484.Tensor

def rectFive (H : ℤ) (j : Fin 5) (k : Fin 3 × Fin 3) : ℤ :=
  ![![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0],
    ![0,1,0,0,0], ![0,0,0,0,H], ![0,0,0,0,1],
    ![0,0,1,0,0], ![0,0,0,0,1], ![0,0,0,1,0]]
    (⟨3*k.1.val+k.2.val, by omega⟩ : Fin 9) j

theorem rectFive_basis (H : ℤ) (x : Fin 3 × Fin 3 → ℤ) :
    ((∀ i j, x (i,j) = x (j,i)) ∧ x (1,1) = H*x (1,2)) ↔
      ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k := by
  have repr (c : Fin 5 → ℤ) (i j : Fin 3) :
      sepBasis H c i j = ∑ l, c l * rectFive H l (i,j) := by
    fin_cases i <;> fin_cases j <;> norm_num [sepBasis,Fin.sum_univ_succ,rectFive,mul_comm]
  constructor
  · rintro ⟨hs,hv⟩
    let t := Matrix.of fun i j => x (i,j)
    obtain ⟨c,hc,uniq⟩ := separation_basis H t (by ext i j; exact hs j i) hv
    refine ⟨c,?_,?_⟩
    · rintro ⟨i,j⟩
      rw [← repr,hc]; rfl
    · intro b hb
      apply uniq
      ext i j
      rw [repr]
      exact (hb (i,j)).symm
  · rintro ⟨c,hc,_⟩
    constructor
    · intro i j
      rw [hc (i,j),hc (j,i),← repr,← repr]
      fin_cases i <;> fin_cases j <;> rfl
    · rw [hc (1,1),hc (1,2),← repr,← repr]
      rfl

theorem rectFive_sample (τ z : ℂ) (H : ℤ) (h : 1 + (H:ℂ) ≠ 0) :
    let t := sepZ τ z - ((z^2 + H*z)/(1+H)) • sepZ τ 1
    (fun k : Fin 3 × Fin 3 => t k.1 k.2) ∈ Submodule.span ℂ
      (Set.range fun j k => (rectFive H j k : ℂ)) := by
  intro t
  obtain ⟨hs,hv⟩ := separation_sample_kernel τ z H h
  have sym (i j : Fin 3) : t i j = t j i :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M j i) hs
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    ⟨![t 0 0,t 0 1,t 0 2,t 2 2,t 1 2],?_⟩
  funext ⟨i,j⟩
  have hd : t 1 1 = (H:ℂ)*t 1 2 := hv
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ,rectFive,hd,mul_comm] <;> exact sym _ _

theorem rectFive_cost (H : ℤ) (h : 1 ≤ H) :
    (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) = (H:ℝ) := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast h
  have hi : 0 ≤ H := by omega
  have hp : (0:ℝ) ≤ H := by linarith
  have eq (j : Fin 5) : ‖fun k => (rectFive H j k : ℝ)‖ = if j = 4 then (H:ℝ) else 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by split <;> positivity)).mpr
      rintro ⟨i,k⟩
      fin_cases i <;> fin_cases k <;> fin_cases j <;>
        norm_num [rectFive, Real.norm_eq_abs,abs_of_nonneg hp] <;> assumption
    · let p : Fin 5 → Fin 3 × Fin 3 := ![(0,0),(0,1),(0,2),(2,2),(1,1)]
      apply le_trans _ (norm_le_pi_norm (fun k => (rectFive H j k : ℝ)) (p j))
      fin_cases j <;> norm_num [p,rectFive,Real.norm_eq_abs,abs_of_nonneg hp]
  simp_rw [eq]
  simp

#print axioms rectFive_basis
#print axioms rectFive_cost


open Real in
theorem rectFive_budget {m shift : ℝ} (hm : 0 < m)
    (hl : 400 ≤ log m / log 2) (hs : shift ≤ 1/50) :
    let H := (2:ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1
    ((2:ℝ) ^ Real.sqrt (log m / log 2)) ^ ((1:ℝ)/4 + shift) *
      (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤ m := by
  intro H
  have hn : 1 ≤ ⌊(19/20 : ℝ) * (log m / log 2)⌋₊ :=
    Nat.le_floor (by push_cast; linarith)
  have hh : 1 ≤ H := by
    have h := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) hn
    unfold H
    omega
  rw [rectFive_cost H hh]
  unfold H
  push_cast
  exact rect_price hm hl hs
#print axioms rectFive_sample
#print axioms rectFive_budget
end Q484.Tensor
