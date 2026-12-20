import Q484.HeightComplex.RankFrameImage
import Q484.Height.WeierstrassAction

namespace Q484.Height
open Q484.HeightFull WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 700000

private theorem rankStopXYfixed {L : Type} [Field L] [CharZero L] [DecidableEq L]
    {E : WeierstrassCurve.Affine L} (c : E.Point →+ E.Point) (inj : Function.Injective c)
    (y : E.Point) (hx : markedX (c y) = markedX y) (hy : markedY (c y) = markedY y) :
    c y = y := by
  cases y with
  | zero => exact map_zero c
  | some a b h =>
    cases he : c (.some a b h) with
    | zero =>
      have hz : Point.some a b h = 0 := inj (he.trans (map_zero c).symm)
      cases hz
    | some x y h' =>
      rw [he] at hx hy
      change x = a at hx
      change 2*y = 2*b at hy
      have e : y = b := mul_left_cancel₀ (by norm_num : (2:L) ≠ 0) hy
      subst x
      subst y
      rfl

variable (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (K L : Type) [Field K] [CharZero K] [DecidableEq K] [Field L] [CharZero L] [DecidableEq L] [Algebra K L]
local notation "Es" => markedShort (algebraMap ℚ K ((W.c₄ : ℚ)/12)) (algebraMap ℚ K ((W.c₆ : ℚ)/216))
set_option quotPrecheck false
local notation "El" => Point ((Es).baseChange L)

theorem rankStopFrameFixed (σ : L →+* L) (c : El →+ El) (inj : Function.Injective c)
    (hx : ∀ y, markedX (c y) = σ (markedX y)) (hy : ∀ y, markedY (c y) = σ (markedY y))
    (A : (W.map (Int.castRingHom ℚ)).Point) :
    c (weierstrassBasePoint (Es) L (rankFrameImage W hW K A)) =
      weierstrassBasePoint (Es) L (rankFrameImage W hW K A) := by
  have rat (q : ℚ) : σ (algebraMap K L (algebraMap ℚ K q)) = algebraMap K L (algebraMap ℚ K q) :=
    DFunLike.congr_fun (Subsingleton.elim (σ.comp ((algebraMap K L).comp (algebraMap ℚ K)))
      ((algebraMap K L).comp (algebraMap ℚ K))) q
  have bx (P : (Es).Point) : markedX (weierstrassBasePoint (Es) L P) = algebraMap K L (markedX P) := by
    cases P with
    | zero => exact (map_zero _).symm
    | some => rfl
  have byy (P : (Es).Point) : markedY (weierstrassBasePoint (Es) L P) = algebraMap K L (markedY P) := by
    cases P with
    | zero => exact (map_zero _).symm
    | some x y h =>
      change 2 * algebraMap K L y = algebraMap K L (2*y)
      rw [map_mul,map_ofNat]
  by_cases hA : A = 0
  · subst A
    simp only [map_zero]
  apply rankStopXYfixed c inj
  · rw [hx,bx,rankFrameImage_X W hW K A hA,rat]
  · rw [hy,byy,rankFrameImage_Y W hW K A hA,rat]

#print axioms rankStopFrameFixed
end Q484.Height
