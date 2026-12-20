import Q484.Unnumbered.AppABridge
import Q484.Unnumbered.AllScale

namespace Q484.Tensor
open Q484.Stopping Filter Asymptotics Real

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Data after deleting the xx coordinate. The number of independent
columns and the basis may vary with each admissible choice. -/
structure SepProjected (κ : Type) [Fintype κ] (m : ℝ) (z H : ℤ) (q : ℚ) (δ : ℝ) where
  n : ℕ
  B : ℕ
  dim : n ≤ 7
  price : (B : ℝ)^(n+1) ≤ m
  a : Fin n → κ → ℤ
  X : Fin 5 → κ → ℤ
  outside : ∃ t, LinearIndependent ℂ (fun i =>
    integralForm ℂ (Fin.cons (α := fun _ => κ → ℤ) (X t) a i))
  basis : ∀ i j, (a i j).natAbs ≤ B
  unit : ∀ i j, |X i j| ≤ 1
  s : Fin n → ℂ
  dist : ∀ i, ‖(((z*(z-1)) • X 0 + ((1-z)*(H+1+z)) • X 1) i : ℂ)*(2*Real.pi*Complex.I) +
    (((z*(z-1)) • (H • X 2 + X 3) + ((1-z)*(H+1+z)) • X 4) i : ℂ) -
    ∑ j, s j * (a j i : ℂ)‖ ≤ δ

theorem SepProjected.tail {m : ℝ} {z H : ℤ} {q : ℚ} {δ : ℝ}
    (p : SepProjected κ m z H q δ)
    (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2)
    (R : ℕ) (hδ : 0 ≤ δ)
    (hcost : Fintype.card κ * (R : ℝ) * δ < 1 / (2*(q.den : ℝ)))
    (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hR : (((p.n+1)*p.n.factorial*p.B^p.n : ℕ) : ℤ) ≤ R) (hH : (R : ℤ) < |H|) :
    ∃ b : ℕ, (b : ℤ) ∣ H+1 ∧ ∃ v : ℤ, z = (b : ℤ)*v ∧ |v| ≤ (R : ℤ) := by
  obtain ⟨t,ht⟩ := p.outside
  obtain ⟨F,hF,hzero,hsize⟩ := sep_minor_form p.a (p.X t) ht p.B p.basis
  obtain ⟨_,he,hf⟩ := sepDistance p.a 0
    ((z*(z-1)) • p.X 0 + ((1-z)*(H+1+z)) • p.X 1)
    ((z*(z-1)) • (H • p.X 2 + p.X 3) + ((1-z)*(H+1+z)) • p.X 4)
    q hq R δ hδ hcost p.s
    (by simpa only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add] using p.dist)
    F hzero (fun i => (hsize _ (by
      intro j
      simp only [Pi.single_apply]
      split <;> norm_num)).trans hR)
    (by rw [map_zero,abs_zero,mul_zero]; exact_mod_cast q.den_pos)
  simp only [map_add,map_smul,smul_eq_mul] at he hf
  refine sepTailBound (u₁ := F (p.X 0)) (u₃ := F (p.X 2)) hz
    ((hsize _ (p.unit 1)).trans hR) ((hsize _ (p.unit 4)).trans hR)
    ((hsize _ (p.unit 3)).trans_lt (hR.trans_lt hH)) ?_ ?_ ?_
  · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
    apply hF
    fin_cases t <;> assumption
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination he
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination hf

end Q484.Tensor
