import Q484.Readout.GridComplete
import Q484.Scales.Simultaneous

namespace Q484.QuantTheta
open Q484.Readout Q484.Scales Filter

/-- Section 5.2. The first coordinate alone accommodates the required sample. -/
theorem zeroGridSample {m aux : ℕ → ℕ} (scale : PaperScale m aux) {k : ℕ}
    (hk : 0 < k) (I : Type) [Fintype I] :
    ∀ᶠ j in atTop,
      let N := m j ^ k
      ∀ [NeZero N], ∃ S : Finset (FullGrid I N),
        S.Nonempty ∧ S.card = ⌈smoothR (m j)^31⌉₊^2 := by
  filter_upwards [scale.m_top.eventually
    (simultaneous_small (show (0:ℝ) < 1 by norm_num) 1 1)] with j hs
  intro N inst
  let L := ⌈smoothR (m j)^31⌉₊^2
  have hL : L < m j := by
    simp only [one_mul, pow_one, Real.rpow_one] at hs
    unfold L
    exact_mod_cast hs
  have hN : L ≤ N := hL.le.trans (Nat.le_self_pow hk.ne' _)
  have hp : 0 < L := pow_pos (Nat.ceil_pos.mpr (pow_pos (smoothR_pos _) 31)) 2
  let e : Fin L ↪ FullGrid I N :=
    ⟨fun i => (Fin.castLE hN i, 0), fun i j hij =>
      Fin.ext (congrArg (fun x : FullGrid I N => x.1.val) hij)⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · exact ⟨e ⟨0, hp⟩, Finset.mem_map.mpr ⟨⟨0, hp⟩, Finset.mem_univ _, rfl⟩⟩
  · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, L]

end Q484.QuantTheta
