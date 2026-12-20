import Mathlib

namespace Q484.Crystal

/-- The two ordered words are independent copies. The common-field input is
chosen before the node. Only the actions at the two words must intertwine.
The decompositions are in rational Betti coordinates. -/
theorem exceptionNeroPairDescent {I J Z E : Type} [Fintype I] [Fintype J]
    [Field E] [Algebra E ℂ] (δ : E) (hd : δ ^ 2 = -3)
    (π : I ≃ J) (a b : I → ℚ) (φ ψ : I → ℂ)
    (hp : ∀ i, φ i = (a i : ℂ) + algebraMap E ℂ δ * (b i : ℂ))
    (hq : ∀ i, ψ i = (a i : ℂ) - algebraMap E ℂ δ * (b i : ℂ))
    (A : Z → Module.End ℂ (I → ℂ)) (B : Z → Module.End ℂ (J → ℂ))
    (inter : ∀ z v i, B z (v ∘ π.symm) (π i) = A z v i) :
    ∃ (p : I → ℚ) (q : J → ℚ),
      (∀ i, (p i : ℂ) = φ i + ψ i) ∧
      (∀ i, (q (π i) : ℂ) = algebraMap E ℂ δ * (φ i - ψ i)) ∧
      ∀ x y : I → E, ∃ (u : I → E) (v : J → E), ∀ z,
        (∑ i, (p i : ℂ) * A z (algebraMap E ℂ ∘ u) i) +
        (∑ j, (q j : ℂ) * B z (algebraMap E ℂ ∘ v) j) =
        (∑ i, φ i * A z (algebraMap E ℂ ∘ x) i) +
        (∑ i, ψ i * A z (algebraMap E ℂ ∘ y) i) := by
  have hd' : (algebraMap E ℂ δ) ^ 2 = -3 := by
    simpa only [map_pow,map_neg,map_ofNat] using congrArg (algebraMap E ℂ) hd
  have hn : algebraMap E ℂ δ ≠ 0 := by
    intro h
    rw [h] at hd'
    norm_num at hd'
  let p (i : I) : ℚ := 2 * a i
  let q (j : J) : ℚ := -6 * b (π.symm j)
  have ep (i : I) : (p i : ℂ) = φ i + ψ i := by
    rw [hp,hq]
    simp only [p,Rat.cast_mul,Rat.cast_ofNat]
    ring
  have eq (i : I) : (q (π i) : ℂ) = algebraMap E ℂ δ * (φ i - ψ i) := by
    rw [hp,hq]
    simp only [q,Equiv.symm_apply_apply,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat]
    linear_combination -2 * (b i : ℂ) * hd'
  refine ⟨p,q,ep,eq,?_⟩
  intro x y
  let u (i : I) := (x i + y i) / 2
  let w (i : I) := (x i - y i) / (2 * δ)
  refine ⟨u,w ∘ π.symm,?_⟩
  have ex : algebraMap E ℂ ∘ x =
      (algebraMap E ℂ ∘ u) + (algebraMap E ℂ δ) • (algebraMap E ℂ ∘ w) := by
    funext i
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,w,
      map_div₀,map_add,map_sub,map_mul,map_ofNat]
    field_simp
    <;> ring
  have ey : algebraMap E ℂ ∘ y =
      (algebraMap E ℂ ∘ u) - (algebraMap E ℂ δ) • (algebraMap E ℂ ∘ w) := by
    funext i
    simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,u,w,
      map_div₀,map_add,map_sub,map_mul,map_ofNat]
    field_simp
    <;> ring
  intro z
  rw [← Equiv.sum_comp π (fun j => (q j : ℂ) * B z (algebraMap E ℂ ∘ (w ∘ π.symm)) j),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ep,eq,ex,ey, map_add,map_sub,map_smul]
  rw [show algebraMap E ℂ ∘ (w ∘ π.symm) = (algebraMap E ℂ ∘ w) ∘ π.symm from rfl,
    inter]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms exceptionNeroPairDescent
end Q484.Crystal

