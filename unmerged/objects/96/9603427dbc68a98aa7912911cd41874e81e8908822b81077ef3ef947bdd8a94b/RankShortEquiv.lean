import Q484.HeightFull.GridModelEquiv
import Q484.HeightComplex.RankMultipleFree
import Q484.HeightFull.MarkedUnitPointSlope
import Q484.CrystalFull.JetModelInvariant
namespace Q484.Height
open Q484.HeightFull WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
local notation "B" => (W.map (Int.castRingHom ℚ))
local notation "D" => (markedShort ((W.c₄ : ℚ)/12) ((W.c₆ : ℚ)/216))

include hW in
theorem rankShortElliptic : (D).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  have e : (W.c₄ : ℚ)^3 - (W.c₆ : ℚ)^2 = 1728*(W.Δ : ℚ) := by
    exact_mod_cast Q484.CrystalFull.jetModel_discriminant W
  have hd : (D).Δ = (W.Δ : ℚ) := by
    generalize (W.Δ : ℚ) = t at e ⊢
    simp only [markedShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    linear_combination e / 1728
  rw [hd]
  exact_mod_cast hW


include hW in
theorem rankLongElliptic : (B).IsElliptic := by
  constructor
  simp only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
  exact_mod_cast hW

def rankShortEquiv : (B).Point ≃+ (D).Point := by
  letI := rankShortElliptic W hW
  letI := rankLongElliptic W hW
  exact gridModelEquiv B D rfl rfl rfl
    (by rw [WeierstrassCurve.map_c₄]; simp only [markedShort,Int.coe_castRingHom]; ring)
    (by rw [WeierstrassCurve.map_c₆]; simp only [markedShort,Int.coe_castRingHom]; ring)

theorem rankShortX (A : (B).Point) (hA : A ≠ 0) :
    markedX (rankShortEquiv W hW A) = bernardiX A + (W.b₂ : ℚ)/12 := by
  cases A with
  | zero => exact (hA rfl).elim
  | some x y h =>
    change x + (B).b₂ / 12 = x + _
    rw [WeierstrassCurve.map_b₂]
    rfl

theorem rankShortY (A : (B).Point) (hA : A ≠ 0) :
    markedY (rankShortEquiv W hW A) =
      2 * bernardiY A + (W.a₁ : ℚ) * bernardiX A + W.a₃ := by
  cases A with
  | zero => exact (hA rfl).elim
  | some x y h =>
    change 2 * (y + ((W.a₁ : ℚ)*x + W.a₃)/2) = 2*y + (W.a₁ : ℚ)*x + W.a₃
    ring

theorem rankShortFree {I : Type} [Fintype I] (P : I → (B).Point)
    (free : LinearIndependent ℤ P) (n : ℕ) (hn : 0 < n) :
    LinearIndependent ℤ (fun i => rankShortEquiv W hW (n • P i)) :=
  rankMultipleImageFree free n hn (rankShortEquiv W hW).toAddMonoidHom (rankShortEquiv W hW).injective

#print axioms rankShortFree
#print axioms rankShortX
#print axioms rankShortY
end
end Q484.Height

