import JActualFourth1419
import Q484.Rank.JointExplicitRank
import Q484.Rank.ValuationShift
import Q484.Mixed.Divisible
import Q484.Mixed.Independence
namespace Q484.Rank
open Q484.Geometry Q484.Mixed

theorem sixth14UnitCoordinates {K L I : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] [Algebra K L] [Fintype I]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (u : Kˣ) (hu : (u : K) = p)
    (f : Kˣ →* Multiplicative L) (hf : NormalizedLog p (algebraMap K L) f)
    (x : I → Kˣ) (hx : independentModP u x) :
    ∃ y : I → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧
      (∀ i, f (y i) = f (x i)) ∧ independentModP u y := by
  letI : IsUltrametricDist L := (local_norm p L).1
  have lift (i : I) : ∃ t ∈ muInfinityPowers u,
      ‖algebraMap K L (x i : K)‖ = ‖algebraMap K L (t : K)‖ := by
    obtain ⟨_,⟨e,m,he,hpow,_⟩,_⟩ := valuation_shift p u hu f hf f 0
      (by rw [hf.kill u hu, map_zero]; rfl) ⟨1,one_pos,fun _ _ => rfl⟩ (x i)
    obtain ⟨t,ht⟩ := unit_pow_onto e he (u ^ m)
    refine ⟨t,⟨e,m,he,ht⟩,?_⟩
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) he.ne').mp
    rw [hpow, ← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ht,
      Units.val_zpow_eq_zpow_val, hu, map_zpow₀, map_natCast, norm_zpow]
  choose t ht hn using lift
  have hind : ∀ n : I → ℤ, (∏ i, x i ^ n i) ∈ muInfinityPowers u ⊔ muInfinityPowers u → n = 0 := by
    intro n h
    rw [sup_idem] at h
    obtain ⟨e,m,he,hm⟩ := (mem_muInfinityPowers u _).mp h
    exact hx n e he m hm
  refine ⟨fun i => x i / t i, ?_, ?_, ?_⟩
  · intro i
    rw [Units.val_div_eq_div_val, map_div₀, norm_div, hn]
    exact div_self (norm_ne_zero_iff.mpr
      ((map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr (t i).ne_zero))
  · intro i
    obtain ⟨e,m,he,hm⟩ := (mem_muInfinityPowers u _).mp (ht i)
    rw [map_div, (hf.kill_iff u hu _).mpr ⟨e,he,m,hm⟩, div_one]
  · intro n e he m hm
    exact Q484.Native1421.fourth14Divide (muInfinityPowers u) (muInfinityPowers u)
      x t ht hind n ⟨e,m,he,hm⟩
end Q484.Rank
