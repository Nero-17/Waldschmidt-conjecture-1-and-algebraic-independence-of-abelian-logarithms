import JU27Minor
import Q484.Unnumbered.AppA

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare

theorem u27_minor_actual {n B : ℕ}
    {W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ)}
    (T : AddSubgroup (lattice W)) [T.FiniteIndex]
    (v : Module.Basis (Fin n) ℤ T)
    (hv : ∀ i j, ((v i).val.val j).natAbs ≤ B)
    (X : (Fin 3 × Fin 3) → ℤ)
    (h : LinearIndependent ℂ (fun i => integralForm ℂ
      (Fin.cons (α := fun _ => (Fin 3 × Fin 3) → ℤ) X (fun j => (v j).val.val) i))) :
    ∃ F : ((Fin 3 × Fin 3) → ℤ) →ₗ[ℤ] ℤ, F X ≠ 0 ∧
      (∀ Y ∈ lattice W, F Y = 0) ∧
      ∀ Y, (∀ j, |Y j| ≤ 1) → |F Y| ≤ ((n+1)*n.factorial*B^n : ℕ) := by
  obtain ⟨F, hX, hf, hs⟩ := sep_minor_form (fun j => (v j).val.val) X h B hv
  exact ⟨F, hX, fun Y hY => u27_minor_on_lattice T v F hf ⟨Y, hY⟩, hs⟩

theorem u27_minor_tail_actual {n B : ℕ}
    {W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ)}
    (T : AddSubgroup (lattice W)) [T.FiniteIndex]
    (v : Module.Basis (Fin n) ℤ T)
    (hv : ∀ i j, ((v i).val.val j).natAbs ≤ B)
    (X : Fin 5 → (Fin 3 × Fin 3) → ℤ)
    (h : ∃ t, LinearIndependent ℂ (fun i => integralForm ℂ
      (Fin.cons (α := fun _ => (Fin 3 × Fin 3) → ℤ) (X t) (fun j => (v j).val.val) i)))
    (hx : ∀ i j, |X i j| ≤ 1)
    (z H R : ℤ) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hR : (((n+1)*n.factorial*B^n : ℕ) : ℤ) ≤ R) (hH : R < |H|)
    (hl : (z*(z-1)) • X 0 + ((1-z)*(H+1+z)) • X 1 ∈ lattice W)
    (hc : (z*(z-1)) • (H • X 2 + X 3) + ((1-z)*(H+1+z)) • X 4 ∈ lattice W) :
    ∃ b : ℕ, (b : ℤ) ∣ H+1 ∧ ∃ w : ℤ, z = (b : ℤ)*w ∧ |w| ≤ R := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨F, hF, van, hs⟩ := u27_minor_actual T v hv (X t) ht
  have he := van _ hl
  have hf := van _ hc
  simp only [map_add, map_smul, smul_eq_mul] at he hf
  refine sepTailBound (u₁ := F (X 0)) (u₃ := F (X 2)) hz
    ((hs _ (hx 1)).trans hR) ((hs _ (hx 4)).trans hR)
    ((hs _ (hx 3)).trans_lt (hR.trans_lt hH)) ?_ ?_ ?_
  · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
    apply hF
    fin_cases t <;> assumption
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination he
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination hf

end Q484.Tensor
