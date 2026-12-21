import JU27Degree
import JU27Uniform
import JU27Exceptional

namespace Q484.U27Actual
open Filter Asymptotics Q484.Tensor Q484.Stopping Q484.Unnumbered20

theorem smallBasis_sameNode {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => Real.log ((p i).B : ℝ)) =o[l] (fun i => Real.log (D i)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, (∀ e : ℕ, e ≤ 9 → 1 ≤ ((p i).B : ℝ)^e ∧
      ((p i).B : ℝ)^e ≤ (m i : ℝ)^ε ∧ ((p i).B : ℝ)^e ≤
      (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) ∧
      Nonempty (EqualSideTest κ (m i) (z i) (H i)) :=
  Q484.JU27Uniform.smallBasis_actual p hD hd
    (Filter.Eventually.of_forall fun i => ju27Degree (p i)) hB ε hε

theorem smallBasis_commonExceptional {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m H : ι → ℕ} {z : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => Real.log ((p i).B : ℝ)) =o[l] (fun i => Real.log (D i))) :
    ∀ᶠ i in l, ∃ s : Finset ℤ,
      s.card ≤ (H i + 1).divisors.card * (2 * ⌊(m i : ℝ) ^ (9/10 : ℝ)⌋₊ + 1) ∧
      (∀ w : ℤ, w ∉ s → ∀ a : ℕ, a ∣ H i + 1 → ∀ v : ℤ, w = (a : ℤ) * v →
        (⌊(m i : ℝ) ^ (9/10 : ℝ)⌋₊ : ℤ) < |v|) ∧
      (∀ e : ℕ, e ≤ 9 → ((p i).B : ℝ)^e ≤ (m i : ℝ) ^ (9/10 : ℝ)) ∧
      Nonempty (EqualSideTest κ (m i) (z i) (H i)) := by
  filter_upwards [smallBasis_sameNode (H := fun i => (H i : ℤ)) p hD hd hB
    (9/10) (by norm_num)] with i hi
  exact ⟨exceptional (H i) ⌊(m i : ℝ) ^ (9/10 : ℝ)⌋₊, card_exceptional _ _,
    fun _ hw => outside_exceptional hw, fun e he => (hi.1 e he).2.1, hi.2⟩

end Q484.U27Actual
