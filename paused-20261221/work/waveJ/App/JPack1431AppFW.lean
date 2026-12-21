import JActualAppNextSparse
namespace Q484.U27Actual
open Filter Asymptotics Q484.Tensor Q484.Stopping Q484.Unnumbered20

theorem no_frequent_dense_smallBasis {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z : ι → ℤ}
    (hm : Tendsto m l atTop) {δ : ℝ} (hδ : 0 < δ)
    (p : ∀ i, SmallNode κ (m i) (z i)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊ - 1))
    (hfreq : ∃ᶠ i in l,
      let k := ⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊
      ∃ W : Finset ℤ, (∀ w ∈ W, ∃ e : ℕ, e ≤ 9 ∧ ∃ a b c d f : ℤ,
        |b| ≤ (((p i).B ^ e : ℕ) : ℤ) ∧ |d| ≤ (((p i).B ^ e : ℕ) : ℤ) ∧
        |f| ≤ (((p i).B ^ e : ℕ) : ℤ) ∧
        w * a = ((2 : ℤ)^k - 1 + 1 + w) * b ∧
        w * (((2 : ℤ)^k - 1) * c + d) = ((2 : ℤ)^k - 1 + 1 + w) * f ∧
        ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0)) ∧
        δ * (m i : ℝ) < (W.card : ℝ)) :
    ¬ ∃ D : ι → ℝ, (∀ᶠ i in l, 1 < D i) ∧
      (∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) ∧
      (fun i => Real.log ((p i).B : ℝ)) =o[l] (fun i => Real.log (D i)) := by
  rintro ⟨D, hD, hd, hB⟩
  have hcount := smallBasis_relation_count hm hδ p hD hd hB
  obtain ⟨i, hi, hupper⟩ := (hfreq.and_eventually hcount).exists
  obtain ⟨W, hrel, hmany⟩ := hi
  exact (not_le_of_gt hmany) (hupper W hrel)

end Q484.U27Actual
