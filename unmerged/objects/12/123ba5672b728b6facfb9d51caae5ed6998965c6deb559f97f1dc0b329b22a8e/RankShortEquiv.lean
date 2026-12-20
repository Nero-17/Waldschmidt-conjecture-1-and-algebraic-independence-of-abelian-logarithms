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
theorem rankShortElliptic : D.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  have e : (W.c₄ : ℚ)^3 - (W.c₆ : ℚ)^2 = 1728*(W.Δ : ℚ) := by
    exact_mod_cast Q484.CrystalFull.jetModel_discriminant W
  have hd : D.Δ = (W.Δ : ℚ) := by
    simp only [markedShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈] at *
    linear_combination e / 1728
  rw [hd]
  exact_mod_cast hW

private def xx (x : ℚ) := x + (W.b₂ : ℚ)/12
private def yy (x y : ℚ) := y + ((W.a₁ : ℚ)*x + W.a₃)/2

include hW in
private theorem rankShortNS (x y : ℚ) :
    B.Nonsingular x y ↔ D.Nonsingular (xx W x) (yy W x y) := by
  letI := rankShortElliptic W hW
  letI : B.IsElliptic := by
    constructor
    simp only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hW
  rw [← equation_iff_nonsingular,← equation_iff_nonsingular,bernardi_complete_square,equation_iff,equation_iff]
  simp only [xx,yy,bernardiCurve,markedShort,WeierstrassCurve.c₄,WeierstrassCurve.c₆]
  push_cast
  constructor <;> intro h <;> linear_combination h

include hW in
private def toRankShort : B.Point → D.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((rankShortNS W hW x y).mp h)

private theorem vert (x y v : ℚ) :
    yy W x y = D.negY (xx W x) (yy W x v) ↔ y = B.negY x v := by
  simp only [negY,xx,yy,markedShort,WeierstrassCurve.map,Int.coe_castRingHom]
  constructor <;> intro h <;> linear_combination h

private theorem sl (x u y v : ℚ) (e₁ : B.Equation x y) (e₂ : B.Equation u v) (h : ¬(x = u ∧ y = B.negY u v)) :
    D.slope (xx W x) (xx W u) (yy W x y) (yy W u v) =
      B.slope x u y v + (W.a₁ : ℚ)/2 := by
  by_cases hx : x = u
  · subst u
    have hy : y ≠ B.negY x v := fun e => h ⟨rfl,e⟩
    have hk := mt (vert W x y v).mp hy
    rw [slope_of_Y_ne rfl hk,slope_of_Y_ne rfl hy]
    have he : yy W x y - D.negY (xx W x) (yy W x y) = y - B.negY x y := by
      simp only [xx,yy,negY,markedShort,WeierstrassCurve.map,Int.coe_castRingHom]
      ring
    rw [he]
    have ey := Y_eq_of_Y_ne e₁ e₂ rfl hy
    subst v
    have hd := sub_ne_zero.mpr hy
    field_simp
    simp only [xx,yy,markedShort,WeierstrassCurve.map,Int.coe_castRingHom,WeierstrassCurve.c₄,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,negY]
    push_cast
    ring
  · have hu : xx W x ≠ xx W u := by simpa [xx] using hx
    rw [slope_of_X_ne hu,slope_of_X_ne hx]
    simp only [xx,yy,add_sub_add_right_eq_sub]
    field_simp
    ring
