import Q484.JointCrystal.ManyArithmeticMatrix
import Q484.JointCrystal.ManyActualEntryLocal
import Q484.JointCrystal.ManyNodePlaces
import Q484.Quant.DiscCardBudget

namespace Q484.JointCrystal
open Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion
open Q484.CrystalFull Q484.Crystal NumberField IsDedekindDomain
open scoped NumberField Classical

theorem many_word_conj {K F S E : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra K ℂ] [Fintype S] [DecidableEq S]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {h n : ℕ}
    (Y : (F →ₐ[ℚ] ℂ) → Words S h → E) (read : E →L[ℂ] ℂ)
    (φ : F →ₐ[K] ℂ) (a : Option (Letter S) → Fin n)
    (hy : ∀ w, read (Y (conjEmbedding (φ.restrictScalars ℚ)) w) =
      star (read (Y (φ.restrictScalars ℚ) w))) :
    read (manyWordSum a Y (conjEmbedding (φ.restrictScalars ℚ))) =
      star (read (manyWordSum a Y (φ.restrictScalars ℚ))) := by
  simp [manyWordSum,map_sum,map_smul,hy,star_sum,star_mul,mul_comm]

set_option maxHeartbeats 2200000 in
theorem many_arithmetic_orbit {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d a l e g : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    ∀ᶠ i in atTop, let U := auxU k (m i)
    ∀ {F K I H : Type} [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] [IsScalarTower ℚ K F]
      [Fintype I] [Fintype H] (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
      (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (N bits t h width : ℕ) (diam : ℝ),
      Module.finrank ℚ K ≤ m i ^ a → N ≤ m i ^ l → Module.finrank K F ≤ N ^ e →
      bits ≤ U → t ≤ U^100 → t*((0+1)*(2*h+1))+1 ≤ m i^d → width ≤ 2^U →
      Fintype.card I + Fintype.card H ≤ 2^(2*U) → 0 ≤ diam → diam ≤ U →
      let places := primesOverFinset place (𝓞 F)
      let T := ↥places × (Option (Letter S) → Fin (t*((0+1)*(2*h+1))+1)) × (F →ₐ[K] ℂ)
      Nonempty T →
      places.card ≤ m i^(a+l*e) ∧
      Real.sqrt (Fintype.card (StationStreams bits width t)) ≤ (2:ℝ)^(U^110) ∧
      (Fintype.card T : ℝ) * (Fintype.card (StationPath bits I (I ⊕ H)) : ℝ)^t ≤ (2:ℝ)^(U^110) ∧
      1+t*(2+2*bits) ≤ U^110 ∧
      diam * (Real.log (Fintype.card (PairedIndex ((m i)^(g+3)) (1+t*(2+2*bits)) T)) /
        Real.log 2) ≤ (U:ℝ)^2 := by
  filter_upwards [disc_actual_card scale hk d (a+l*e) (g+3) (Option (Letter S)),
    ((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop 8)] with i cards hu
  intro U F K I H _ _ _ _ _ _ _ _ _ _ p _ _ place _ _ N bits t h width diam hK hN hd hb ht hn hw hi
    hdiam hdu places T hne
  have hf : Module.finrank ℚ F ≤ m i^(a+l*e) := by
    rw [← Module.finrank_mul_finrank ℚ K F,pow_add,pow_mul]
    exact Nat.mul_le_mul hK (hd.trans (Nat.pow_le_pow_left hN _))
  obtain ⟨hc,_,hp⟩ := cards (G := K) places bits t 0 (2*h+1) ((m i)^(g+3))
    (word_places p place F) hf hb ht hn le_rfl
  obtain ⟨rows,count,deg⟩ := disc_card_tail hu hb ht hw hi hc
  letI : Nonempty T := hne
  exact ⟨manyNodePlaces p place hK hN hd,rows,count,deg,paired_overhead (T := T) hp hdiam hdu⟩

end Q484.JointCrystal

