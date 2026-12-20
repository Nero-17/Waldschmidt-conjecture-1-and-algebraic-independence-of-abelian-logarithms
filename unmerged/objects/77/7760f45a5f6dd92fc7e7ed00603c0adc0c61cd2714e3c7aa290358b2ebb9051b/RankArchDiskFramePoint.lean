import Q484.HeightFull.RankArchShortBaseChange
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk Q484.HeightGrid Q484.HeightFull PowerSeries
open scoped Classical
set_option maxHeartbeats 2700000
variable {F L : Type} [Field F] [CharZero F] [DecidableEq F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (B : WeierstrassCurve.Affine ℤ)
local notation "D" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
local notation "C₀" => WeierstrassCurve.map B (Int.castRingHom F)
theorem rankArchDiskFramePoint [(D).IsElliptic] (W T : PowerSeries ℚ_[p])
    (hw : LongWEquation D W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField D W))
    (σ : F →+* L) [((C₀).map σ).IsElliptic] (U Z : PowerSeries L)
    (hu : LongWEquation ((C₀).map σ) U)
    (hZ : derivative (X*Z) = PowerSeries.subst (X*Z) (longField ((C₀).map σ) U))
    (q : (M).toAffine.Point →+ ℚ_[p]) (log : (D).toAffine.Point →+ ℚ_[p])
    (same : log.comp (bernardiActualPoint B p) = q)
    (n : ℕ) (law : ∀ X₀ : (D).toAffine.Point,
      ‖log (n • X₀)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • X₀ = longGroupPoint D W T (log (n • X₀)))
    (A : (M).toAffine.Point) (ha : n • A ≠ 0)
    (H : AddSubgroup ((C₀).map σ).toAffine.Point) (e : parameterDisk p L ≃+ H)
    (he : ∀ r : parameterDisk p L, (e r).val = longGroupPoint ((C₀).map σ) U Z r.val)
    (hz : ‖algebraMap ℚ_[p] L (q (n • A))‖ ≤ ((p:ℝ)^6)⁻¹)
    (J : WeierstrassCurve.Affine F) [J.IsElliptic]
    (h₁ : J.a₁ = 0) (h₂ : J.a₂ = 0) (h₃ : J.a₃ = 0)
    (s4 : σ J.a₄ = -((C₀).map σ).c₄/48) (s6 : σ J.a₆ = -((C₀).map σ).c₆/864)
    (P : J.Point) (hn : P ≠ 0)
    (hx : markedX P = algebraMap ℚ F (bernardiX (n • A) + (B.b₂ : ℚ)/12))
    (hy : markedY P = algebraMap ℚ F
      (2 * bernardiY (n • A) + (B.a₁ : ℚ) * bernardiX (n • A) + B.a₃)) :
    rankArchDiskLong J σ ((C₀).map σ) h₁ h₂ h₃ s4 s6 P =
      (e ⟨algebraMap ℚ_[p] L (q (n • A)),hz⟩).val := by
  let f := algebraMap ℚ_[p] L
  let z := q (n • A)
  have hq : ‖z‖ ≤ ((p:ℝ)^6)⁻¹ := by simpa only [z,norm_algebraMap'] using hz
  have eq : bernardiActualPoint B p (n • A) = longGroupPoint D W T z := by
    unfold z
    rw [← same,AddMonoidHom.comp_apply,map_nsmul]
    exact (law _).2
  have nz := (map_ne_zero_iff _ (bernardiActualPoint_injective B p)).mpr ha
  have zn : z ≠ 0 := fun h => nz (by rw [eq,h,longGroupPoint_zero])
  obtain ⟨hxy,hpnt⟩ := bernardiActualPoint_coordinates B p _ ha
  rw [hpnt,longGroupPoint] at eq
  split at eq
  · obtain ⟨xx,yy⟩ := WeierstrassCurve.Affine.Point.some.inj eq
    have hc₄ : f ((D).c₄/12) = ((C₀).map σ).c₄/12 := by
      simp only [WeierstrassCurve.map_c₄,map_div₀,map_ofNat,Int.coe_castRingHom,map_intCast]
    have hc₆ : f ((D).c₆/216) = ((C₀).map σ).c₆/216 := by
      simp only [WeierstrassCurve.map_c₆,map_div₀,map_ofNat,Int.coe_castRingHom,map_intCast]
    obtain ⟨x,y⟩ := rankArchShortBaseChange p D W T
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₁)
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₂)
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₃)
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₄)
      (IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₆) hw hflow _ U Z hu hZ hc₄ hc₆ z hq
    have ex : σ (markedX P) = longShortX ((C₀).map σ) U Z (f z) := by
      rw [← x,hx,longShortX,← xx,WeierstrassCurve.map_b₂]
      simp [f,map_ofNat]
    have ey : σ (markedY P) = longShortY ((C₀).map σ) U Z (f z) := by
      rw [← y,hy,longShortY,← xx,← yy]
      simp [f,WeierstrassCurve.map,map_ofNat]
      rfl
    obtain ⟨inj,hx',hy'⟩ := rankArchDiskLong_spec J σ ((C₀).map σ) h₁ h₂ h₃ s4 s6
    have rn : (e ⟨f z,hz⟩).val ≠ 0 := by
      intro h
      exact zn ((map_eq_zero_iff f f.injective).mp (congrArg Subtype.val
        ((map_eq_zero_iff e e.injective).mp (Subtype.ext h))))
    rw [he] at rn ⊢
    change _ = longGroupPoint _ U Z (f z)
    change longGroupPoint _ U Z (f z) ≠ 0 at rn
    unfold longGroupPoint at rn ⊢
    split
    · apply Q484.Signed.sigma_affineCoords_ext ((map_ne_zero_iff _ inj).mpr hn)
        (by intro h; contradiction)
      · exact add_right_cancel ((hx' P hn).symm.trans ex)
      · have xeq := add_right_cancel ((hx' P hn).symm.trans ex)
        have yeq := (hy' P hn).symm.trans ey
        unfold longShortY at yeq
        rw [xeq] at yeq
        exact mul_left_cancel₀ (by norm_num : (2:L) ≠ 0)
          (add_right_cancel (add_right_cancel yeq))
    · split at rn <;> contradiction
  · contradiction
#print axioms rankArchDiskFramePoint
end Q484.Height


