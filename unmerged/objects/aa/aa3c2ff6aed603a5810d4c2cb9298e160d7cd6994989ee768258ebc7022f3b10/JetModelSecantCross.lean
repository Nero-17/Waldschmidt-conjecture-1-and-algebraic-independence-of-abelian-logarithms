import Q484.CrystalFull.JetModelSecant
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
private theorem cross (A B C R Z a b c d Y h k : K)
    (e : Y*(a-c)+(A-B)*a*(a+h)-(C-B)*c*(c+h) = (A-C)*(A+B+C+k))
    (r : R = a^2+h*a-k-A-B) (z : Z = c^2+h*c-k-C-B)
    (u : (a+b+h)*(C-R) = Y+(a+c+h)*(C-B))
    (v : (c+d+h)*(A-Z) = Y+(a+c+h)*(A-B))
    (hr : C ≠ R) (hz : A ≠ Z) : a+b = c+d := by
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hr) (sub_ne_zero.mpr hz))
  subst R Z
  linear_combination (A-(c^2+h*c-k-C-B))*u - (C-(a^2+h*a-k-A-B))*v + (a+c+h)*e

theorem jetSec_step (P T U : W.Point) (hp : P ≠ 0) (ht : T ≠ 0)
    (ne : affineCoords W P false ≠ affineCoords W T false)
    (ut : affineCoords W U false ≠ affineCoords W T false)
    (ur : affineCoords W U false ≠ affineCoords W (P+T) false) :
    (jetSec W P T + jetSec W (P+T) U + W.a₁) *
      (affineCoords W U false - affineCoords W (P+T) false) =
    (2*affineCoords W T true + W.a₁*affineCoords W T false + W.a₃) +
      (jetSec W P T + jetSec W U T + W.a₁) * (affineCoords W U false - affineCoords W T false) := by
  rw [jetSec_symm W (P+T) U]
  have eq (Q : W.Point) (h : affineCoords W U false ≠ affineCoords W Q false) :
      jetSec W U Q * (affineCoords W U false - affineCoords W Q false) =
      affineCoords W U true - affineCoords W Q true := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  linear_combination eq _ ur - eq _ ut - (jetSec_add W P T hp ht ne).2

theorem jetSec_cocycle (P T U : W.Point) (hp : P ≠ 0) (ht : T ≠ 0) (hu : U ≠ 0)
    (pt : affineCoords W P false ≠ affineCoords W T false)
    (ut : affineCoords W U false ≠ affineCoords W T false)
    (ur : affineCoords W U false ≠ affineCoords W (P+T) false)
    (pz : affineCoords W P false ≠ affineCoords W (T+U) false) :
    jetSec W P T + jetSec W (P+T) U = jetSec W T U + jetSec W P (T+U) := by
  rw [add_comm T U] at pz ⊢
  rw [jetSec_symm W T U,jetSec_symm W P (U+T)]
  refine cross _ _ _ _ _ _ _ _ _ (2*affineCoords W T true + W.a₁*affineCoords W T false + W.a₃)
    W.a₁ W.a₂ ?_ (jetSec_add W P T hp ht pt).1 (jetSec_add W U T hu ht ut).1
    (jetSec_step W P T U hp ht pt ut ur) ?_ ur pz
  · linear_combination jetSec_eqn W P T hp ht pt - jetSec_eqn W U T hu ht ut
  · rw [add_comm (jetSec W P T) (jetSec W U T)]
    exact jetSec_step W U T P hu ht ut pt pz
end Q484.CrystalFull
