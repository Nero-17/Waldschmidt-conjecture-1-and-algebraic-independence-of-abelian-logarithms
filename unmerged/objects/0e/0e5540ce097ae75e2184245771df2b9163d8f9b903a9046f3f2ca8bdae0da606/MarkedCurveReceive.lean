import Q484.HeightFull.MarkedCurveConstants
namespace Q484.HeightFull
open Q484.Height.MarkedProjection
open scoped Classical
variable {F I Cp : Type} [Field F] [CharZero F] {K : I → Type}
    [NormedField Cp] [IsUltrametricDist Cp]
set_option maxHeartbeats 1600000
theorem markedCurveReceive (a : Values (F:=F) K) (g₂ g₃ : I → F)
    (t xp xm : ∀ i, K i → F) (eq : MarkedCurveEquations a g₂ g₃ t xp xm)
    (σ : F →+* Cp) (p : ℕ) (shift : Cp) (C : ℝ) (hc : 0 ≤ C)
    (hp : (p:ℝ)^12 ≤ Real.exp C) (hs : ‖shift‖ ≤ Real.exp C)
    (fixed : ∀ j, ‖σ (curveCoefficient g₂ g₃ a.U t j)‖ ≤ Real.exp C)
    (rows : ∀ z, markedAbscissas a xp xm z → ‖σ z - shift‖ ≤ (p:ℝ)^12) :
    ∀ z, markedCurveOutputs a z → ‖σ z‖ ≤ Real.exp (4*C) := by
  let v : AbsoluteValue F ℝ := {
    toFun := fun z => ‖σ z‖
    map_mul' := fun x y => by simp [norm_mul]
    nonneg' := fun _ => norm_nonneg _
    eq_zero' := fun z => by simp
    add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }
  apply eq.bound (by norm_num) v C hc
  · intro x y
    change ‖σ (x+y)‖ ≤ Real.exp C * max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) (Real.one_le_exp hc))
  intro z hz
  rcases curveInputsSplit a g₂ g₃ a.U t (fun i j => rfl) xp xm z hz with ⟨j,rfl⟩|h
  · exact fixed j
  · have bd := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((rows z h).trans hp) hs)
    rw [sub_add_cancel] at bd
    exact bd

theorem markedCurveReceiveRatio {ok : Prop} (a : Values (F:=F) K)
    (σ : F →+* Cp) (C H : ℝ) (hc : 0 ≤ C) (hH : 4*C ≤ H)
    (curve : ok → ∀ z, markedCurveOutputs a z → ‖σ z‖ ≤ Real.exp (4*C))
    (hx : ok → ‖σ a.X‖ ≤ Real.exp H) (hb : ok → ∀ i, ‖σ (a.B i)‖ ≤ Real.exp H)
    (units : ok → ∀ i j, ‖σ (a.Y i j)‖ ≤ Real.exp H ∧ ‖σ ((a.Y i j)⁻¹)‖ ≤ Real.exp H) :
    ∀ j : Unit × P K, ‖σ (ratio (point ok a) j)‖ ≤ Real.exp H := by
  exact markedCurveRatioPlace a (fun z => ‖σ z‖) (by simp) (by simp) H
    ((mul_nonneg (by norm_num) hc).trans hH) hx hb
    (fun h z hz => (curve h z hz).trans (Real.exp_le_exp.mpr hH))
    (fun h i j => ⟨H,le_rfl,units h i j⟩)
#print axioms markedCurveReceive
#print axioms markedCurveReceiveRatio
end Q484.HeightFull
