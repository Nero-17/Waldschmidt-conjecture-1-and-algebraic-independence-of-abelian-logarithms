import JU27Joint
import JU27Sample

namespace Q484.U27Actual
open Filter Asymptotics Q484.Tensor Q484.Stopping Q484.Unnumbered20

theorem smallBasis_integerSample {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊ - 1))
    {D : ι → ℝ} (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => Real.log ((p i).B : ℝ)) =o[l] (fun i => Real.log (D i))) :
    ∀ᶠ i in l,
      let k := ⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊
      let H := (2 : ℕ)^k - 1
      let B := ⌊(m i : ℝ) ^ (9/10 : ℝ)⌋₊
      (H : ℤ) = (2 : ℤ)^k - 1 ∧
      (exceptional H B).card ≤ (k + 1) * (2 * B + 1) ∧
      (∀ e : ℕ, e ≤ 9 → (p i).B ^ e ≤ B ∧ (p i).B ^ e ≤
        ((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index) ∧
      (∀ w : ℤ, w ∉ exceptional H B → ∀ a : ℕ, a ∣ H + 1 →
        ∀ v : ℤ, w = (a : ℤ) * v → ∀ e : ℕ, e ≤ 9 →
          (((p i).B ^ e : ℕ) : ℤ) < |v|) ∧
      Nonempty (EqualSideTest κ (m i) (z i) ((2 : ℤ)^k - 1)) := by
  filter_upwards [smallBasis_sameNode
    (H := fun i => (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊ - 1)
    p hD hd hB (9/10) (by norm_num)] with i hi
  intro k H B
  obtain ⟨hcast, hcard, _, hout⟩ := sample_exceptional (m i)
  have hfloor (e : ℕ) (he : e ≤ 9) : (p i).B ^ e ≤ B := by
    unfold B
    apply Nat.le_floor
    rw [Nat.cast_pow]
    exact (hi.1 e he).2.1
  refine ⟨hcast, hcard, fun e he => ⟨hfloor e he, ?_⟩, ?_, hi.2⟩
  · exact_mod_cast (hi.1 e he).2.2
  · intro w hw a ha v hv e he
    exact lt_of_le_of_lt (Int.ofNat_le.mpr (hfloor e he)) (hout w hw a ha v hv)

end Q484.U27Actual
