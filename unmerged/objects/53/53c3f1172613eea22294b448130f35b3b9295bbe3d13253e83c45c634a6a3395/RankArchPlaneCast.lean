import Q484.HeightComplex.RankArchDiskLong
import Q484.HeightFull.RankStopWaveCast
namespace Q484.Height
open Q484.HeightFull
set_option maxHeartbeats 650000
variable {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]

theorem rankArchPlaneMap {K : Type} [Field K] [CharZero K] [Algebra K F]
    (M₀ : WeierstrassCurve F) (g₂ g₃ : K) (σ : F →+* L)
    (eq₂ : algebraMap K F g₂ = M₀.c₄/12) (eq₃ : algebraMap K F g₃ = M₀.c₆/216) :
    ((markedShort g₂ g₃).baseChange F).a₄ = -M₀.c₄/48 ∧
    ((markedShort g₂ g₃).baseChange F).a₆ = -M₀.c₆/864 ∧
    σ ((markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄/48 ∧
    σ ((markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆/864 ∧
    σ (algebraMap K F g₂) = (M₀.map σ).c₄/12 ∧
    σ (algebraMap K F g₃) = (M₀.map σ).c₆/216 := by
  have r4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M₀.c₄/48 := by
    change algebraMap K F (-g₂/4) = _
    rw [map_div₀,map_neg,map_ofNat,eq₂]
    ring
  have r6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M₀.c₆/864 := by
    change algebraMap K F (-g₃/4) = _
    rw [map_div₀,map_neg,map_ofNat,eq₃]
    ring
  refine ⟨r4,r6,?_,?_,?_,?_⟩ <;>
    simp only [r4,r6,eq₂,eq₃,WeierstrassCurve.map_c₄,WeierstrassCurve.map_c₆,
      map_div₀,map_neg,map_ofNat]

theorem rankArchPlaneCast (K : Type) [Field K] [NumberField K] [Algebra K F]
    (D : WeierstrassCurve.Affine ℤ) (σ : F →+* L) :
    let M₀ := WeierstrassCurve.map D (Int.castRingHom F)
    let g₂ := algebraMap ℚ K ((D.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ K ((D.c₆ : ℚ)/216)
    ((markedShort g₂ g₃).baseChange F).a₄ = -M₀.c₄/48 ∧
    ((markedShort g₂ g₃).baseChange F).a₆ = -M₀.c₆/864 ∧
    σ ((markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄/48 ∧
    σ ((markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆/864 ∧
    σ (algebraMap K F g₂) = (M₀.map σ).c₄/12 ∧
    σ (algebraMap K F g₃) = (M₀.map σ).c₆/216 := by
  intro M₀ g₂ g₃
  obtain ⟨h₂,h₃⟩ := rankStopWaveCast D F
  apply rankArchPlaneMap M₀ g₂ g₃ σ
  · exact (show algebraMap K F g₂ = algebraMap ℚ F ((D.c₄ : ℚ)/12) by simp [g₂,map_ofNat]).trans h₂
  · exact (show algebraMap K F g₃ = algebraMap ℚ F ((D.c₆ : ℚ)/216) by simp [g₃,map_ofNat]).trans h₃

#print axioms rankArchPlaneMap
#print axioms rankArchPlaneCast
end Q484.Height
