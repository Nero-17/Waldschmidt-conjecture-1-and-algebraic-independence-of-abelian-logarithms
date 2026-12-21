import JWord1450Bounds
import JPath1431Cost
namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth
open scoped Classical NumberField
variable {X U F A : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Field F] [NumberField F]

theorem word1450_cost (letters : U → Matrix X X F) (s : Finset A)
    (coeff : A → F) (digits : A → List U) (corr : Matrix X X F)
    (m : ℕ) (hlen : ∀ a ∈ s, (digits a).length ≤ m)
    (D : Ideal (𝓞 F)) (hne : D ≠ ⊥) (d a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hd : normalizedLogNorm D ≤ d * Real.log 2)
    (hk : ((1 + s.card * (Fintype.card X) ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ a)
    (hl : ∀ u i j, IdealClears D (letters u i j) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (letters u i j)‖ ≤ (2 : ℝ) ^ h)
    (hc : ∀ r ∈ s, IdealClears D (coeff r) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (coeff r)‖ ≤ (2 : ℝ) ^ h)
    (hr : ∀ i j, IdealClears D (corr i j) ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (corr i j)‖ ≤ (2 : ℝ) ^ h) :
    let M := (∑ r ∈ s, coeff r • ((digits r).map letters).prod) + corr
    ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧ (∀ i j, IdealClears G (M i j)) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (M i j)‖) ≤
          (((m + 2 : ℕ) : ℝ) * d + (a + ((m + 2 : ℕ) : ℝ) * h)) := by
  intro M
  let P := fun x : F => IdealClears D x ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ ≤ (2 : ℝ) ^ h
  have h0 : P 0 := by
    refine ⟨fun _ _ => ⟨0, by simp⟩, ?_⟩
    intro σ
    rw [map_zero, norm_zero]
    positivity
  have h1 : P 1 := by
    refine ⟨fun z _ => ⟨z, by simp⟩, ?_⟩
    intro σ
    rw [map_one, norm_one]
    exact Real.one_le_rpow (by norm_num) hh
  let factors := fun z : X × X => word1450Sample letters s coeff digits corr z.1 z.2
  have valid (z : X × X) (p : Word1450Path X s digits) (k : Fin (word1450Length s digits p)) :
      P (factors z p k) :=
    word1450_sample_mem P letters s coeff digits corr hl h0 h1 hc hr z.1 z.2 p k
  have hc' : ((Finset.univ : Finset (Word1450Path X s digits)).card : ℝ) ≤ (2 : ℝ) ^ a := by
    rw [Finset.card_univ]
    exact (Nat.cast_le.mpr (word1450_card (X := X) s digits m hlen)).trans hk
  obtain ⟨hne',hclear,_,hsize⟩ := path1431_cost (fun _ : Unit => D) {()}
    (fun _ : X × X => Finset.univ) (word1450Length s digits) factors
    (m + 2) d a h ha hh (fun _ _ => hne) (fun _ _ => hd) (fun _ => hc')
    (fun _ p _ => word1450_length_le s digits m hlen p)
    (fun z p _ k => ⟨(), Finset.mem_singleton_self _, (valid z p k).1⟩)
    (fun z p _ k => (valid z p k).2)
  refine ⟨_,hne',?_,?_⟩
  · intro i j
    dsimp only [M]
    rw [word1450_sample_sum]
    exact hclear (i,j)
  · intro σ i j
    dsimp only [M]
    rw [word1450_sample_sum]
    simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using hsize σ (i,j)
end Q484.TraceFull
