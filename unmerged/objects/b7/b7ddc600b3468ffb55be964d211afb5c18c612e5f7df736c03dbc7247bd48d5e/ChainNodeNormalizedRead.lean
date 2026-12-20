import Q484.SingleCrystal.ChainNodeFinitePrice
import Q484.SingleCrystal.ChainOriginRead
import Q484.HeightFull.MarkedLocalLongModel
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Upper Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
open scoped Classical
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
local notation "WindowLabels" => (upperMarks (I:=I))

theorem chainNodeNormalizedRead {K : Type} [Field K] [CharZero K]
    (L : Type) [NontriviallyNormedField L] [Algebra K L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (M : Bool → WeierstrassCurve K)
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (u t : ∀ i, WindowLabels i → K) :
    let g₂ := fun i => (M i).c₄ / 12
    let g₃ := fun i => (M i).c₆ / 216
    let W := fun i => markedShort (g₂ i) (g₃ i)
    ∀ {H : Type} [AddCommGroup H] (q : ∀ i, WindowLabels i → (W true).Point)
      (read : (W true).Point →+ H) (P : I → H), LinearIndependent ℤ P →
      ∀ e : I → ℤ, (∀ i, e i ≠ 0) → (∀ i, read (q i ⟨i,le_rfl⟩) = e i • P i) →
    ‖(p : L)‖ = (p : ℝ)⁻¹ ∧
    (Nonempty I → ∃ pt : (W true).Point, addOrderOf pt = 0) ∧
    (∀ {F V : Type} [Field F] [CharZero F] [Algebra K F] (embed : V → (F →+* L)),
      (∀ v z, ‖embed v (algebraMap K F z)‖ = ‖algebraMap K L z‖) →
      ∀ i, let S := (W i).baseChange F
           let E := (M i).baseChange F
           S.a₁ = 0 ∧ S.a₂ = 0 ∧ S.a₃ = 0 ∧ S.a₄ = -E.c₄ / 48 ∧ S.a₆ = -E.c₆ / 864 ∧
           (∀ v, ‖embed v E.a₁‖ ≤ 1) ∧ (∀ v, ‖embed v E.a₂‖ ≤ 1) ∧
           (∀ v, ‖embed v E.a₃‖ ≤ 1) ∧ (∀ v, ‖embed v E.a₄‖ ≤ 1) ∧
           (∀ v, ‖embed v E.a₆‖ ≤ 1)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ (p:ℝ)^12 ≤ Real.exp C ∧
    (∀ i j, ‖algebraMap K L (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j)‖ ≤ Real.exp C) ∧
    (∀ i j, ‖algebraMap K L (curveCoefficient (K:=fun _ : Unit => WindowLabels i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j)‖ ≤ Real.exp C) := by
  intro g₂ g₃ W H _ q read P ind e he diag
  refine ⟨?_, chainOriginRead q read P ind e he diag, ?_, chainNodeFinitePrice L g₂ g₃ u t p⟩
  · rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  · intro F V _ _ _ embed normBase i
    exact markedLocalLongModel (M i) (algebraMap K L) (integral i).1 (integral i).2.1
      (integral i).2.2.1 (integral i).2.2.2.1 (integral i).2.2.2.2 (g₂ i) (g₃ i) rfl rfl embed normBase

#print axioms chainNodeNormalizedRead
end Q484.JointCrystal
