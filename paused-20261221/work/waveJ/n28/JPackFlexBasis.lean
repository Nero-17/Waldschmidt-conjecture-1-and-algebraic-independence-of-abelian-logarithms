import JPackFlexAffine
import JActualNextHorizontal
import Q484.CrystalFull.LegendreShiftActual
namespace Q484.N28
open Q484.Crystal WeierstrassCurve
variable {K : Type} [NormedField K] [CharZero K]

noncomputable def flexBasis (u z : K) : Matrix (Fin 2) (Fin 2) K :=
  legendreShiftR z * !![1/u,0;0,u]

theorem flexBasis_det {u : K} (hu : u ≠ 0) (z : K) : (flexBasis u z).det = 1 := by
  rw [flexBasis,Matrix.det_mul]
  simp [legendreShiftR,Matrix.det_fin_two,hu]

theorem flexBasis_long (a r s u z : K) (hu : u ≠ 0) (hs : s^2 = 3*r-(1+a)) :
    flexBasis u z *
      !![1,0;(Q484.Katz.entry77AffineCurve (flexCenter s u) (flexDirection r u) a z).b₂/12,1] =
      !![1/u,0;(r-z)/u,u] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flexBasis,legendreShiftR,Matrix.mul_apply,Fin.sum_univ_two,b₂,
      Q484.Katz.entry77AffineCurve,flexCenter,flexDirection] <;>
    field_simp <;> ring_nf <;> rw [hs] <;> ring

theorem flexBasis_horizontal {a z e u : K} {f df g dg : ℕ → K}
    (ha : a ≠ 0) (hb : a ≠ 1) (hu : u ≠ 0)
    (hf : LegendreTaylor a f df) (hg : LegendreTaylor a g dg)
    (B : Matrix (Fin 2) (Fin 2) K) (hB : IsUnit B.det)
    (h : localFrame a z f df g dg * !![1,0;-e,1] * flexBasis u a * B = flexBasis u z) :
    localFrame a z f df g dg = flexBasis u z * B⁻¹ * (flexBasis u a)⁻¹ * !![1,0;e,1] :=
  horizontal_frame_identification ha hb hf hg hf hg rfl rfl rfl rfl
    (flexBasis u a) (flexBasis u z) B hB (by rw [flexBasis_det hu]; exact isUnit_one) h

end Q484.N28
