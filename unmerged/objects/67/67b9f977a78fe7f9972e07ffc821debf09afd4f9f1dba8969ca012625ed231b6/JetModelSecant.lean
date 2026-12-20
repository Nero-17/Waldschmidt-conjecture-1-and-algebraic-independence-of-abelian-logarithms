import Q484.Crystal.TraceSlopeBallSum
import Q484.Crystal.TraceSlopeCoordinate
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
noncomputable def jetSec (P Q : W.Point) : K :=
  (affineCoords W P true - affineCoords W Q true) /
  (affineCoords W P false - affineCoords W Q false)

theorem jetSec_symm (P Q : W.Point) : jetSec W P Q = jetSec W Q P := by
  unfold jetSec
  rw [← neg_sub (affineCoords W Q true),← neg_sub (affineCoords W Q false),neg_div_neg_eq]

theorem jetSec_eqn (P T : W.Point) (hp : P ≠ 0) (ht : T ≠ 0)
    (ne : affineCoords W P false ≠ affineCoords W T false) :
    let A := affineCoords W P false
    let B := affineCoords W T false
    let y := affineCoords W T true
    let a := jetSec W P T
    (2*y+W.a₁*B+W.a₃)*a + (A-B)*a*(a+W.a₁) + W.a₁*y =
       A^2+A*B+B^2+W.a₂*(A+B)+W.a₄ := by
  have p := affineCoords_curve W P hp
  have t := affineCoords_curve W T ht
  simp [affineLinear,affineCubic] at p t
  have e : affineCoords W P true = affineCoords W T true +
      jetSec W P T * (affineCoords W P false - affineCoords W T false) := by
    rw [jetSec,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]; ring
  rw [e] at p
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  dsimp only
  linear_combination p - t

theorem jetSec_add (P T : W.Point) (hp : P ≠ 0) (ht : T ≠ 0)
    (ne : affineCoords W P false ≠ affineCoords W T false) :
    let A := affineCoords W P false
    let B := affineCoords W T false
    let y := affineCoords W T true
    let a := jetSec W P T
    affineCoords W (P+T) false = a^2+W.a₁*a-W.a₂-A-B ∧
    affineCoords W (P+T) true = -y-a*(affineCoords W (P+T) false-B)-
      W.a₁*affineCoords W (P+T) false-W.a₃ := by
  have neg : T ≠ -P := fun h => ne ((trace_slope_coordinate_iff W P T hp ht).mpr (.inr h))
  obtain ⟨x,y⟩ := trace_slope_ball_sum W T P ht hp neg
  rw [slope_of_X_ne ne.symm,add_comm T P] at x y
  dsimp only
  rw [jetSec_symm W P T,jetSec,x,y,addY,negAddY,negY,addX]
  constructor <;> ring
end Q484.CrystalFull
