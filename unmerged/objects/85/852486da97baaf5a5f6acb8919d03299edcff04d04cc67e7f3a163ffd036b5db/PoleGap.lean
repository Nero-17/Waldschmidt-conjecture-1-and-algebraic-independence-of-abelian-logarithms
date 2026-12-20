import Q484.HeightComplex.PeriodTruncation
namespace Q484.Height
open scoped Classical
set_option maxHeartbeats 800000

theorem hpPoleGap {I : Type} [Fintype I] (P : FW.Periods) (S : I → Finset ℂ)
    (distinct : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k, u-v = FW.period P k → u = v) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k : ℤ × ℤ,
      u ≠ v ∨ k ≠ 0 → gap ≤ ‖u-v-FW.period P k‖ := by
  let U := Finset.univ.biUnion S
  let B := ∑ u ∈ U, ‖u‖
  obtain ⟨T,hT⟩ := hpPeriodBox P (B+B+1)
  let V := ((U ×ˢ U) ×ˢ T).image (fun a => ‖a.1.1-a.1.2-FW.period P a.2‖)
  let D := insert (1 : ℝ) (V.filter (0 < ·))
  have hd : D.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨D.min' hd,?_,fun i u hu v hv k hk => ?_⟩
  · rcases Finset.mem_insert.mp (D.min'_mem hd) with h | h
    · rw [h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  by_cases h : 1 ≤ ‖u-v-FW.period P k‖
  · exact (D.min'_le 1 (Finset.mem_insert_self ..)).trans h
  have hu' : u ∈ U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩
  have hv' : v ∈ U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩
  have hb : ∀ w ∈ U, ‖w‖ ≤ B := fun w hw =>
    Finset.single_le_sum (f := fun a => ‖a‖) (fun _ _ => norm_nonneg _) hw
  have ht : k ∈ T := by
    apply hT
    calc
      _ = ‖(u-v)-(u-v-FW.period P k)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hb u hu') (hb v hv'))) (le_of_not_ge h))
  apply D.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨((u,v),k),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu',hv'⟩,ht⟩,rfl⟩,?_⟩)
  apply norm_pos_iff.mpr
  intro hz
  have he := sub_eq_zero.mp hz
  have huv := distinct i u hu v hv k he
  rw [huv,sub_self] at he
  have h0 := P.independent k.1 k.2 (by simpa [FW.period] using he.symm)
  exact hk.elim (fun hn => hn huv) (fun hn => hn (Prod.ext
    (by exact_mod_cast h0.1) (by exact_mod_cast h0.2)))

#print axioms hpPoleGap
end Q484.Height
