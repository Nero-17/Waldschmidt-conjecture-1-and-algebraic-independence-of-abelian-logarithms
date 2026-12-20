import Q484.HeightFull.ChosenTowerLocal

open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000

theorem chosenTowerLocalBase {I F B K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (hN : ¬ p ∣ N)
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (root : ZMod N → F) (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (hz : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹)
    (w : Multiplicative (Fin d → ZMod N)) :
    let β := fun _ : PsiAxis I => lab
    let coord := fun _ : PsiAxis I => coordinates
    let x := chosenManyGeneratorPoint e β coord root w
    let t := (columnSplit I N (w.toAdd ∘ e.symm)).1.1.val
    (∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹) ∧
    (∀ i a, chosenShiftBase x σ n z i a = (n:K)*((t:K)/(N:K))*z (.inl (.inl (i,a)))) ∧
    (∀ i r, σ (x (directPsiAxis i r)) =
      σ (coordinates (chosenGeneratorBase lab (w.toAdd ∘ e.symm) (.inl i)) r)) := by
  intro β coord x t
  have hu : ‖(N:K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N,norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hN)
  have he (i : I) (a : Fin 2) : chosenShiftBase x σ n z i a =
      (n:K)*((t:K)/(N:K))*z (.inl (.inl (i,a))) := by
    change σ (n:F) * σ ((t:F)/(N:F)) * _ = _
    rw [map_div₀,map_natCast,map_natCast,map_natCast]
  refine ⟨?_,he,fun _ _ => rfl⟩
  intro i a
  rw [he,norm_mul,norm_mul,norm_div,hu,div_one]
  have hn := mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one K n)
    (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K t)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  refine (mul_le_of_le_one_left (norm_nonneg _) hn).trans
    ((hz (.inl (i,a))).trans ?_)
  simpa only [one_div] using one_div_le_one_div_of_le
      (by positivity : 0 < (p:ℝ)^6) (pow_le_pow_right₀ hp1 (by decide : 6 ≤ 39))

#print axioms chosenTowerLocalBase
end Q484.Signed.Direct
