import Q484.HeightFull.ChosenTowerDiskMove
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Height Q484.Signed.Direct
open scoped Classical
variable {F L B G V : Type} [Field F] [CharZero F] [NontriviallyNormedField L]
    [CharZero L] [IsUltrametricDist L] [AddCommGroup B] [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] {N : ℕ} [NeZero N]

theorem chosenJinSmall (cop : ¬ p ∣ N) (n : ℕ) (g : F →+* L) (pt : V → L) (i : V)
    (hz : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖g ((n:F)/N) * pt i‖ ≤ ((p:ℝ)^6)⁻¹ := by
  have hu : ‖(N:L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N,norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
  rw [map_div₀,map_natCast,map_natCast,norm_mul,norm_div,hu,div_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one L n)).trans hz

theorem chosenJinMove (cop : ¬ p ∣ N) (n : ℕ) (g : F →+* L) (pt : V → L) (i : V)
    (hz : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹)
    (E : WeierstrassCurve L) [E.IsElliptic] (W Z : PowerSeries L)
    (D : AddSubgroup E.toAffine.Point) (param : parameterDisk p L ≃+ D)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint E W Z q.val)
    (inc : B →+ E.toAffine.Point) (π : G →+ B) (R Q : G) (T : B)
    (hT : N • T = 0) (hQ : N • Q = n • R)
    (hs : rankArchTorusRow π (D.comap inc) Q = QuotientAddGroup.mk' (D.comap inc) T)
    (hR : inc (π R) = longGroupPoint E W Z (pt i)) :
    ‖g ((n:F)/N) * pt i‖ ≤ ((p:ℝ)^6)⁻¹ ∧
    inc (π Q) = inc T + longGroupPoint E W Z (g ((n:F)/N) * pt i) := by
  have hu := chosenJinSmall p cop n g pt i hz
  refine ⟨hu, chosenTowerDiskMove p E W Z D param he inc π R Q T n 1 hT
    (by rw [one_smul,hQ]) hs _ _ hz hu hR ?_⟩
  rw [map_div₀,map_natCast,map_natCast,Nat.cast_one]
  ring
#print axioms chosenJinSmall
#print axioms chosenJinMove
end Q484.HeightGrid
