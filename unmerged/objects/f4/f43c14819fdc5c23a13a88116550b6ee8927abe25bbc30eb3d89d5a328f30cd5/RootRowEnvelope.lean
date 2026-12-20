import Q484.MixedFull.JetRowCosts

namespace Q484.Mixed
open Q484.Local NumberField
open scoped Classical
set_option maxHeartbeats 2000000

theorem rootRow_le {F : Type} [Field F] (v : F → ℝ)
    (hn : ∀ x, 0 ≤ v x) (hp : ∀ x (k : ℕ), v (x^k) = v x ^ k)
    {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) {x y : F} (h : y^N = x^j)
    {b : ℝ} (hb : 0 ≤ b) (hx : v x ≤ Real.exp b) : v y ≤ Real.exp b := by
  apply le_of_pow_le_pow_left₀ hN.ne' (Real.exp_pos b).le
  rw [← hp, h, hp]
  exact (pow_le_pow_left₀ (hn x) hx j).trans (pow_le_pow_right₀ (Real.one_le_exp hb) hj)

theorem rootRowEnvelope {F I T : Type} [Field F] [NumberField F] {N : ℕ}
    (x : T → Fˣ) (row : I → ℕ) (y : I → T → Fˣ) (hN : 0 < N)
    (hr : ∀ i, row i ≤ N) (hy : ∀ i t, (y i t : F)^N = (x t : F)^row i)
    {H : ℝ} (hx : jointEnvelope (K := F) (fun z => ∃ t, (x t : F) = z ∨ (x t : F)⁻¹ = z) H) :
    jointEnvelope (K := F) (fun z => ∃ i t, (y i t : F) = z ∨ (y i t : F)⁻¹ = z) H := by
  obtain ⟨f,a,hf,ha,fin,arch,cost⟩ := hx
  refine ⟨f,a,hf,ha,?_,?_,cost⟩
  · rintro v _ ⟨i,t,h|h⟩ <;> subst_vars
    · exact rootRow_le v (fun z => apply_nonneg v z) (map_pow v) hN (hr i) (hy i t)
        (hf v) (fin v _ ⟨t,Or.inl rfl⟩)
    · exact rootRow_le v (fun z => apply_nonneg v z) (map_pow v) hN (hr i)
        (by rw [inv_pow,hy,inv_pow]) (hf v) (fin v _ ⟨t,Or.inr rfl⟩)
  · rintro v _ ⟨i,t,h|h⟩ <;> subst_vars
    · exact rootRow_le (fun z => ‖v.embedding z‖) (fun _ => norm_nonneg _)
        (by intros; simp [map_pow,norm_pow]) hN (hr i) (hy i t) (ha v) (arch v _ ⟨t,Or.inl rfl⟩)
    · exact rootRow_le (fun z => ‖v.embedding z‖) (fun _ => norm_nonneg _)
        (by intros; simp [map_pow,norm_pow]) hN (hr i)
        (by rw [inv_pow,hy,inv_pow]) (ha v) (arch v _ ⟨t,Or.inr rfl⟩)

#print axioms rootRowEnvelope
end Q484.Mixed

