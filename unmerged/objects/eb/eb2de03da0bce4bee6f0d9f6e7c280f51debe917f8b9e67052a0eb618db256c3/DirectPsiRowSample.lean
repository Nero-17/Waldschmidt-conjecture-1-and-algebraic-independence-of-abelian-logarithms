import Q484.HeightFull.ChosenSampleFee
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local
variable {F : Type} [Field F] [NumberField F] {d N : ℕ} [NeZero N]

theorem psiRowSample (R W H : ℝ) (hd : 1 ≤ d) (hN : ⌈R^31⌉₊^2 ≤ N)
    (hr : 2 ≤ R) (hw : 1 ≤ W) (hf : ballThreshold F / Real.log 2 ≤ W)
    (hH : 0 ≤ H) (hh : H ≤ W * Real.log 2) :
    ∃ (sample : Finset (Fin d → ZMod N)) (B : ℕ),
      sample.card = ⌈R^31⌉₊^2 ∧ sample.Nonempty ∧ ⌈R^31⌉₊^2 ≤ sample.card ∧
      R^31 ≤ (⌈R^31⌉₊ : ℝ) ∧ 0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
      (sample.card : ℝ) ≤ R^64 ∧ (B : ℝ) ≤ W * R^66 := by
  classical
  have hc : ⌈R^31⌉₊^2 ≤ (Finset.univ : Finset (Fin d → ZMod N)).card := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact hN.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (NeZero.pos N) hd)
  obtain ⟨sample,_,hs⟩ := Finset.exists_subset_cardinality_eq hc
  obtain ⟨hp,hsz,B,hb,hB⟩ := chosen_sample_fee sample R W H hr hw hs hf hh
  refine ⟨sample,B,hs,Finset.card_pos.mp ?_,hs.ge,hp,hH,hb,hsz,hB⟩
  rw [hs]
  have hr' : 0 < R := by linarith
  positivity

#print axioms psiRowSample
end Q484.Signed.Direct
