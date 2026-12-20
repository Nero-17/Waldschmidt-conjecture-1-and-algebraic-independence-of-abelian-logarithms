import Q484.HeightFull.ChosenJinBaseField
namespace Q484.Height
open Q484.HeightFull Q484.HeightDisk Q484.HeightGrid Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1800000
variable {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [IsUltrametricDist L] [CompleteSpace L]

variable [CharZero K] [DecidableEq K] [DecidableEq F]

theorem chosenJinBaseParams (M : WeierstrassCurve K) (τ : F →ₐ[K] L)
    [(M.map (algebraMap K L)).IsElliptic] :
    let E := M.map (algebraMap K L)
    let J := markedShort (M.c₄/12) (M.c₆/216)
    ∀ [J.IsElliptic] [(J.baseChange F).IsElliptic],
    let h₄ : J.a₄ = -M.c₄/48 := by change -(M.c₄/12)/4 = _; ring
    let h₆ : J.a₆ = -M.c₆/864 := by change -(M.c₆/216)/4 = _; ring
    let s4 : algebraMap K L J.a₄ = -E.c₄/48 := by
      rw [h₄,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : algebraMap K L J.a₆ = -E.c₆/864 := by
      rw [h₆,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := rankArchDiskLong J (algebraMap K L) E rfl rfl rfl s4 s6
    let incF := rankArchDiskLong (J.baseChange F) τ.toRingHom E
      (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F))
      ((τ.commutes J.a₄).trans s4) ((τ.commutes J.a₆).trans s6)
    ∀ {I G V : Type} [AddCommGroup G] [AddCommGroup V]
      (P : I → J.Point) (n : ℕ) (r : G) (π : I → G →+ V) (φ : V →+ (J.baseChange F).Point)
      (base : ∀ i, φ (π i r) = weierstrassBasePoint J F ((n:ℤ) • P i))
      (p : ℕ) (W Z : PowerSeries L) (pt : I → L),
      (∀ i, ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹ ∧ n • inc (P i) = longGroupPoint E W Z (pt i)) →
      ∀ i, ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹ ∧ (incF.comp φ) (π i r) = longGroupPoint E W Z (pt i) := by
  intro E J _ _ h₄ h₆ s4 s6 inc incF I G V _ _ P n r π φ base p W Z pt deep i
  refine ⟨(deep i).1,?_⟩
  rw [AddMonoidHom.comp_apply,base,natCast_zsmul]
  exact (chosenJinBaseField M τ J rfl rfl rfl h₄ h₆ (n • P i)).trans
    ((map_nsmul inc n (P i)).trans (deep i).2)
#print axioms chosenJinBaseParams
end Q484.Height

