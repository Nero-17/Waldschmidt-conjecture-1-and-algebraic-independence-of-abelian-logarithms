import Q484.HeightFull.ChosenJinBase
namespace Q484.Height
open Q484.HeightDisk Q484.HeightGrid Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1800000
variable {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [IsUltrametricDist L] [CompleteSpace L]

theorem chosenJinBaseFieldMap (M : WeierstrassCurve K) (τ : F →ₐ[K] L) :
    (M.map (algebraMap K F)).map τ.toRingHom = M.map (algebraMap K L) := by
  cases M
  simp [WeierstrassCurve.map,τ.commutes]

variable [DecidableEq K] [DecidableEq F]
theorem chosenJinBaseField (M : WeierstrassCurve K) (τ : F →ₐ[K] L)
    (J : WeierstrassCurve.Affine K) [J.IsElliptic] [(J.baseChange F).IsElliptic]
    (h1 : J.a₁ = 0) (h2 : J.a₂ = 0) (h3 : J.a₃ = 0)
    (h4 : J.a₄ = -M.c₄/48) (h6 : J.a₆ = -M.c₆/864)
    [hE : (M.map (algebraMap K L)).IsElliptic] :
    let E := M.map (algebraMap K L)
    let h₄ : algebraMap K L J.a₄ = -E.c₄/48 := by
      rw [h4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let h₆ : algebraMap K L J.a₆ = -E.c₆/864 := by
      rw [h6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := rankArchDiskLong J (algebraMap K L) E h1 h2 h3 h₄ h₆
    let incF := rankArchDiskLong (J.baseChange F) τ.toRingHom E
      ((congrArg (algebraMap K F) h1).trans (map_zero _))
      ((congrArg (algebraMap K F) h2).trans (map_zero _))
      ((congrArg (algebraMap K F) h3).trans (map_zero _))
      ((τ.commutes J.a₄).trans h₄) ((τ.commutes J.a₆).trans h₆)
    ∀ P : J.Point, incF (weierstrassBasePoint J F P) = inc P := by
  intro E h₄ h₆ inc incF P
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some (τ (algebraMap K F x) - E.b₂/12)
      (τ (algebraMap K F y)-(E.a₁*(τ (algebraMap K F x)-E.b₂/12)+E.a₃)/2) _ =
      Point.some (algebraMap K L x - E.b₂/12)
      (algebraMap K L y-(E.a₁*(algebraMap K L x-E.b₂/12)+E.a₃)/2) _
    simp only [τ.commutes]
#print axioms chosenJinBaseFieldMap
#print axioms chosenJinBaseField
end Q484.Height
