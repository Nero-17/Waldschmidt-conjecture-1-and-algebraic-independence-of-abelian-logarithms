import Q484.HeightFull.MarkedCurvePoints
import Q484.HeightFull.MarkedLocalLongNorm

namespace Q484.HeightGrid
open Q484.HeightFull Q484.Local Q484.Division NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 1800000

theorem entry75JinShiftedModels {K D F : Type} [Field K] [Field D] [Field F]
    [CharZero F] [Algebra K F] [Algebra K D]
    (M : Bool → WeierstrassCurve K) (g₂ g₃ : Bool → K)
    (eq₂ : ∀ b, g₂ b = (M b).c₄/12) (eq₃ : ∀ b, g₃ b = (M b).c₆/216)
    (e : F →ₐ[K] D) :
    let Ds := fun b => (markedShort (g₂ b) (g₃ b)).baseChange F
    let Ms := fun b => (M b).map (algebraMap K F)
    (∀ b, (Ds b).a₁ = 0) ∧ (∀ b, (Ds b).a₂ = 0) ∧ (∀ b, (Ds b).a₃ = 0) ∧
    (∀ b, (Ds b).a₄ = -(Ms b).c₄/48) ∧ (∀ b, (Ds b).a₆ = -(Ms b).c₆/864) ∧
    (∀ b, ((Ds b).map e.toRingHom).toAffine = (markedShort (g₂ b) (g₃ b)).baseChange D) := by
  intro Ds Ms
  refine ⟨fun _ => map_zero (algebraMap K F),fun _ => map_zero (algebraMap K F),
    fun _ => map_zero (algebraMap K F),?_,?_,?_⟩
  · intro b
    change algebraMap K F (-(g₂ b)/4) = -((M b).map (algebraMap K F)).c₄ / 48
    rw [eq₂,WeierstrassCurve.map_c₄,map_div₀,map_neg,map_div₀,map_ofNat,map_ofNat]
    ring
  · intro b
    change algebraMap K F (-(g₃ b)/4) = -((M b).map (algebraMap K F)).c₆ / 864
    rw [eq₃,WeierstrassCurve.map_c₆,map_div₀,map_neg,map_div₀,map_ofNat,map_ofNat]
    ring
  · intro b
    have he : e.toRingHom.comp (algebraMap K F) = algebraMap K D := RingHom.ext (fun z => e.commutes z)
    change ((markedShort (g₂ b) (g₃ b)).map (e.toRingHom.comp (algebraMap K F))).toAffine = _
    rw [he]
    rfl

theorem entry75JinShiftedIntegral {K F L A : Type} [Field K] [Field F] [Algebra K F]
    [NormedField L] [Algebra K L] {T : A → Type} [∀ v, NormedField (T v)]
    (M : Bool → WeierstrassCurve K)
    (integral : ∀ b, ‖algebraMap K L (M b).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M b).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₆‖ ≤ 1)
    (g : ∀ v, F →+* T v) (hn : ∀ v z, ‖g v (algebraMap K F z)‖ = ‖algebraMap K L z‖) :
    let Ms := fun b => (M b).map (algebraMap K F)
    ∀ v b, ‖g v (Ms b).a₁‖ ≤ 1 ∧ ‖g v (Ms b).a₂‖ ≤ 1 ∧ ‖g v (Ms b).a₃‖ ≤ 1 ∧
      ‖g v (Ms b).a₄‖ ≤ 1 ∧ ‖g v (Ms b).a₆‖ ≤ 1 := by
  intro Ms v b
  have bound (z : K) (h : ‖algebraMap K L z‖ ≤ 1) : ‖g v (algebraMap K F z)‖ ≤ 1 :=
    (hn v z).trans_le h
  obtain ⟨h₁,h₂,h₃,h₄,h₆⟩ := integral b
  exact ⟨bound _ h₁,bound _ h₂,bound _ h₃,bound _ h₄,bound _ h₆⟩
theorem entry75JinShiftedReceive {K F L : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [NormedField L] [Algebra K L] [IsAlgClosed L] [IsUltrametricDist L]
    (M : Bool → WeierstrassCurve K)
    (integral : ∀ b, ‖algebraMap K L (M b).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M b).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M b).a₆‖ ≤ 1)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L)) :
    let Ms := fun b => (M b).map (algebraMap K F)
    let g := fun v => algebraMap F (receiveField F p place v)
    ∀ v b, ‖g v (Ms b).a₁‖ ≤ 1 ∧ ‖g v (Ms b).a₂‖ ≤ 1 ∧ ‖g v (Ms b).a₃‖ ≤ 1 ∧
      ‖g v (Ms b).a₄‖ ≤ 1 ∧ ‖g v (Ms b).a₆‖ ≤ 1 := by
  intro Ms g
  apply entry75JinShiftedIntegral M integral g
  have hn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  obtain ⟨σ,_,hσ⟩ := placeEmbedding K F L p hn place heq
  intro v z
  rw [← hσ,AlgHom.commutes]

#print axioms entry75JinShiftedReceive
#print axioms entry75JinShiftedModels
#print axioms entry75JinShiftedIntegral
end Q484.HeightGrid
