import Q484.HeightFull.DiscFrameMark
import Q484.HeightFull.GridPhysicalValues

namespace Q484.Height.MarkedProjection
open PowerSeries Q484.HeightDisk Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods
noncomputable section
set_option maxHeartbeats 1800000
variable {K L M : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) [NontriviallyNormedField M] [CharZero M]
    [IsUltrametricDist M] [CompleteSpace M]

theorem gridParameterDisk (τ : L →+* M) (Q : Point (W.baseChange L))
    {p : ℝ} (hp : 2 ≤ p) (F : PowerSeries M)
    (hx : UnitBound p F) (hy : UnitBound (p^2) (ySeries F))
    (z : M) (hz : ‖z‖ ≤ (p^6)⁻¹) (zn : z ≠ 0)
    (eqX : τ (gridAffineX W Q) = hValue F z / z^2)
    (eqY : τ (gridAffineY W Q) = -2 * hValue (ySeries F) z / z^3) :
    τ (gridParameter W Q) = discSection (sSeries F) z := by
  have hp1 : 1 ≤ p := by linarith
  have hx3 := hx.mono hp1 (le_self_pow₀ hp1 (by decide : (3:ℕ) ≠ 0))
  have hy3 := hy.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3))
  have hn : hValue (ySeries F) z ≠ 0 :=
    norm_ne_zero_iff.mp (((hy3.disk hp (by decide)).1.norm_hValue hz).trans_ne one_ne_zero)
  rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat,eqX,eqY,discSection,sSeries,
    unitRatio hp hx3 hy3 hz]
  field_simp

theorem gridParameterTransition (τ : L →+* M)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] M]
    (A T : PowerSeries M) (a₁ b₂ : M)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (z t q : M) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (htz : ‖t‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (zn : z ≠ 0) (qn : q ≠ 0) (sn : z+q ≠ 0)
    (R P : Point (W.baseChange L))
    (xy : ∀ (V : Point (W.baseChange L)) (r : M),
      (V = R ∧ r = z) ∨ (V = P ∧ r = q) ∨ (V = R+P ∧ r = z+q) →
      let F := longX A T b₂
      τ (gridAffineX W V) = hValue F r / r^2 ∧
      τ (gridAffineY W V) = -2 * hValue (ySeries F) r / r^3) :
    let F := longX A T b₂
    let σ := discSection (sigmaSeries F)
    τ (gridParameter W R) ≠ 0 ∧ τ (gridParameter W (R+P)) ≠ 0 ∧
    τ (gridParameter W R / gridParameter W (R+P)) *
      (τ (gridParameter W P) * σ (z+q) / (σ z * σ q) * NormedSpace.exp (-t*q)) =
      Q484.HeightDisk.rationalFrame (scalarSeries F) z t q := by
  intro F σ
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  obtain ⟨hx,_,hy,_⟩ := longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hzq := (IsUltrametricDist.norm_add_le_max z q).trans (max_le hz hq)
  have hr := xy R z (.inl ⟨rfl,rfl⟩)
  have hq' := xy P q (.inr (.inl ⟨rfl,rfl⟩))
  have hsum := xy (R+P) (z+q) (.inr (.inr ⟨rfl,rfl⟩))
  obtain ⟨_,_,_,h⟩ := discFrame_mark p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂ z t q hz htz hq
  obtain ⟨h1,h2,_,_,he⟩ := h zn qn sn
  rw [map_div₀,gridParameterDisk W τ R hp2 F hx hy z hz zn hr.1 hr.2,
    gridParameterDisk W τ P hp2 F hx hy q hq qn hq'.1 hq'.2,
    gridParameterDisk W τ (R+P) hp2 F hx hy _ hzq sn hsum.1 hsum.2]
  exact ⟨h1,h2,he⟩

#print axioms gridParameterTransition

#print axioms gridParameterDisk
end
end Q484.Height.MarkedProjection
