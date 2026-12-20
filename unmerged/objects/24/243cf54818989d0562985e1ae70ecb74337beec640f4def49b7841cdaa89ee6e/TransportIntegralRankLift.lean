import Q484.CrystalFull.JetModelBall
namespace Q484.Crystal
open IsLocalRing
variable {K F : Type*} [NormedField K] [IsUltrametricDist K] [Field F]
    (O : ValuationSubring F) (ι : F →+* K) (α : O →+* traceTransportBall K)
    [IsLocalHom α] (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))

include hvα in
theorem transport_integral_rank_lift (a : O) (ha : a ≠ 0)
    (b : O) (hb : residue O b = 0) : ∃ n : ℕ, a ∣ b^n := by
  have hα (x : O) : (α x : K) = ι (x:F) := DFunLike.congr_fun hvα x
  have ha' : ι (a:F) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr
    (fun e => ha (Subtype.ext e))
  have hsmall : ‖ι (b:F)‖ < 1 := by
    rw [← hα]
    apply (Q484.CrystalFull.jetModelBall_residue_zero_iff _).mp
    rw [← IsLocalRing.ResidueField.map_residue,hb,map_zero]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ha') hsmall
  refine ⟨n,?_⟩
  rcases PreValuationRing.dvd_total a (b^n) with h | h
  · exact h
  obtain ⟨z,hz⟩ := h
  have e := congrArg (fun x : O => ι (x:F)) hz
  change ι (a:F) = ι ((b:F)^n * (z:F)) at e
  rw [e,map_mul,map_pow,norm_mul,norm_pow] at hn
  exact (not_lt_of_ge (mul_le_of_le_one_right (by positivity)
    (show ‖ι (z:F)‖ ≤ 1 from by rw [← hα]; exact (α z).property)) hn).elim
#print axioms transport_integral_rank_lift
end Q484.Crystal
