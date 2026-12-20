import Q484.SingleCrystal.StreamHalfScale
import Q484.HeightGrid.TestCount
import Q484.Scales.CoordinateSize
namespace Q484.SingleCrystal
open NumberField IsDedekindDomain Q484.Scales Filter Module
open scoped Classical
set_option synthInstance.maxSize 8192
theorem streamPrincipalCard {k : ℕ} (hk : 0 < k) (e L₀ w : ℕ) :
    ∀ᶠ m : ℕ in atTop,
    ∀ {K F L P : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Field L] [NumberField L] [Algebra K F] [Algebra L F] [FiniteDimensional L F]
      [Algebra L ℂ] [Fintype P] [DecidableEq P]
      (place : Ideal (𝓞 K)) [place.IsMaximal] (n : ℕ),
      finrank ℚ F ≤ m^e → 0 < n → n ≤ m^L₀ → Fintype.card P ≤ w →
      Nonempty (↥(primesOverFinset place (𝓞 F)) × (P → Fin n) × (F →ₐ[L] ℂ)) ∧
      Fintype.card (F →ₐ[ℚ] ℂ) ≤ m^e ∧ Fintype.card (F →ₐ[L] ℂ) ≤ m^e ∧
      (primesOverFinset place (𝓞 F)).card ≤ m^e ∧
      Fintype.card (↥(primesOverFinset place (𝓞 F)) × (P → Fin n) × (F →ₐ[L] ℂ)) ≤
        2^((auxU k m)^2) := by
  filter_upwards [coordinate_half hk (e+(L₀*w+e)),U_pos k] with m h hu
  intro K F L P _ _ _ _ _ _ _ _ _ _ _ _ place _ n hF hn hN hw
  have hp : place ≠ ⊥ := NeZero.ne _
  have hf : (primesOverFinset place (𝓞 F)).card ≤ finrank K F := by
    rw [← Ideal.sum_ramification_inertia (𝓞 F) K F hp]
    calc
      _ = ∑ _w ∈ primesOverFinset place (𝓞 F), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w hw
        haveI : w.IsPrime := ((mem_primesOverFinset_iff hp (𝓞 F)).mp hw).1
        haveI : w.LiesOver place := ((mem_primesOverFinset_iff hp (𝓞 F)).mp hw).2
        haveI : w.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal w place
        rw [Ideal.ramificationIdx'_eq_ramificationIdx place w hp,
          Ideal.inertiaDeg'_eq_inertiaDeg place w]
        exact Nat.mul_pos (w.ramificationIdx_pos (𝓞 K)) (w.inertiaDeg_pos (𝓞 K))

  have hv : (primesOverFinset place (𝓞 F)).card ≤ m^e := by
    refine hf.trans (le_trans ?_ hF)
    rw [← finrank_mul_finrank ℚ K F]
    exact Nat.le_mul_of_pos_left _ finrank_pos
  have hl : Fintype.card (F →ₐ[L] ℂ) ≤ m^e := by
    rw [AlgHom.card]
    apply le_trans _ hF
    rw [← finrank_mul_finrank ℚ L F]
    exact Nat.le_mul_of_pos_left _ finrank_pos
  have hvpos : (primesOverFinset place (𝓞 F)).Nonempty := by
    by_contra h0
    have hs := Ideal.sum_ramification_inertia (𝓞 F) K F hp
    rw [Finset.not_nonempty_iff_eq_empty.mp h0,Finset.sum_empty] at hs
    exact (Nat.ne_of_gt (show 0 < finrank K F from finrank_pos)) hs.symm
  have hlpos : Nonempty (F →ₐ[L] ℂ) := by
    apply Fintype.card_pos_iff.mp
    rw [AlgHom.card]
    exact finrank_pos
  obtain ⟨v,hv'⟩ := hvpos
  refine ⟨⟨⟨⟨v,hv'⟩,(fun _ => ⟨0,hn⟩),Classical.choice hlpos⟩⟩,by rw [AlgHom.card]; exact hF,hl,hv,?_⟩
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
  refine le_trans ?_ (h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_))
  · rw [pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul hv (Nat.mul_le_mul
      ((Nat.pow_le_pow_right hn hw).trans (Nat.pow_le_pow_left hN _)) hl)
  · exact (Nat.div_le_self _ _).trans (by simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < auxU k m from hu) (show 1 ≤ 2 by decide))
#print axioms streamPrincipalCard
end Q484.SingleCrystal

