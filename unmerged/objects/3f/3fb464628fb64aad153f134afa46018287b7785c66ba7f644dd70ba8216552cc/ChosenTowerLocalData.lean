import Q484.HeightFull.Rank63JointCofinal
import Q484.HeightFull.MarkedOrbitLocalMatched
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries Q484.Signed Filter Topology
open scoped Classical
local instance localDataPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (B : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p.val])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
set_option maxHeartbeats 2600000
theorem chosenTowerLocalData (hB : B.Δ ≠ 0)
    [top : ∀ w, TopologicalSpace (bernardiFibre B w)]
    [IsTopologicalAddGroup (bernardiFibre B p)] [CompactSpace (bernardiFibre B p)]
    [T2Space (bernardiFibre B p)] [TotallyDisconnectedSpace (bernardiFibre B p)]
    (topology : ∀ w, top w = rankProjectiveTopology B w)
    {R₀ : PowerSeries ℚ} (chart : SigmaFormalChart (bernardiCurve B) R₀)
    (q : (M).toAffine.Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint B p.val) (𝓝 0),
      q A = bernardiActualLog B p.val chart (bernardiActualPoint B p.val A))
    {I : Type} [Fintype I] [LinearOrder I] (R : I → (M).toAffine.Point)
    (free : LinearIndependent ℤ R) :
    ∃ W T : PowerSeries ℚ_[p.val], LongWEquation E W ∧ derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧ ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → k ∣ n →
    ∀ l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val], ∀ i : I,
    let A := n • R i
    let z := rank63Frame B p.val (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R₀) l q R n
    let a := z (.inl (.inl (i,0)))
    ‖a‖ ≤ ((p.val:ℝ)^6)⁻¹ ∧ a ≠ 0 ∧
    ((bernardiX A + (B.b₂ : ℚ)/12 : ℚ) : ℚ_[p.val]) = hValue (longX W⁻¹ T (E).b₂) a / a^2 ∧
    ((2*bernardiY A + (B.a₁:ℚ)*bernardiX A + B.a₃ : ℚ) : ℚ_[p.val]) =
      -2*hValue (ySeries (longX W⁻¹ T (E).b₂)) a / a^3 ∧
    z (.inr i) = longL E W T a := by
  haveI : (E).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hB
  obtain ⟨W,T,hw,hflow,m,hm,log,_,same,_,law,_,_⟩ := markedOrbitLocalAligned p.val B chart q eq
  obtain ⟨k,hk,near⟩ := markedOrbitChiNear B p topology chart q eq
  refine ⟨W,T,hw,hflow,m*k,Nat.mul_pos hm hk,?_⟩
  intro n hn hd l i A z a
  have hmn := dvd_trans (dvd_mul_right m k) hd
  have hkn := dvd_trans (dvd_mul_left k m) hd
  have hA : A ≠ 0 := cm_point_free free i n hn
  obtain ⟨nz,hv,chi⟩ := near n hkn (R i) hA
  have ha : a = q A := by unfold A; rw [map_nsmul,nsmul_eq_mul]; rfl
  have he := law n hmn (bernardiActualPoint B p.val (R i))
  rw [← map_nsmul,← AddMonoidHom.comp_apply,same] at he
  have h₁ : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
  have hq : ‖q A‖ ≤ ((p.val:ℝ)^6)⁻¹ :=
    he.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h₁ (by decide)))
  obtain ⟨h,eqA⟩ := bernardiActualPoint_coordinates B p.val A hA
  have pt : bernardiActualPoint B p.val A = longGroupPoint E W T (q A) := he.2
  rw [eqA,longGroupPoint] at pt
  split at pt
  · rw [WeierstrassCurve.Affine.Point.some.injEq] at pt
    rw [ha]
    refine ⟨hq,nz,?_,?_,?_⟩
    · push_cast
      have hb : (B.b₂ : ℚ_[p.val]) = (E).b₂ := by rw [WeierstrassCurve.map_b₂]; rfl
      rw [pt.1,hb]
      unfold longPointX
      ring
    · push_cast
      rw [pt.1,pt.2]
      unfold longPointY
      change 2 * _ + (E).a₁ * _ + (E).a₃ = _
      ring
    · change cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[p.val])) (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R₀) a = _
      rw [ha]
      exact chi.trans (markedOrbitZeta p.val E W T
        (IsUltrametricDist.norm_intCast_le_one _ B.a₁)
        (IsUltrametricDist.norm_intCast_le_one _ B.a₂)
        (IsUltrametricDist.norm_intCast_le_one _ B.a₃)
        (IsUltrametricDist.norm_intCast_le_one _ B.a₄)
        (IsUltrametricDist.norm_intCast_le_one _ B.a₆)
        hw hflow _ hq nz _ (markedOrbitLongX B p.val chart W T hw hflow) hv)
  · contradiction
#print axioms chosenTowerLocalData
end Q484.HeightFull


