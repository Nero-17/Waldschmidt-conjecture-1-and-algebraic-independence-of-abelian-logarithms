import Q484.Crystal.TracePointMap

namespace Q484.CrystalFull
open Q484.Crystal

variable {K : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K)
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L]

theorem deuring72_point_coords (P : E.toAffine.Point) (b : Bool) :
    affineCoords (E.map (algebraMap K L)).toAffine (traceKernelPointHom E L P) b =
      algebraMap K L (affineCoords E.toAffine P b) := by
  rw [traceKernelPointHom_apply]
  cases P with
  | zero => exact (map_zero (algebraMap K L)).symm
  | some x y hp => cases b <;> rfl

theorem deuring72_point_range (Q : (E.map (algebraMap K L)).toAffine.Point)
    (h : ∀ b, ∃ c : K, algebraMap K L c =
      affineCoords (E.map (algebraMap K L)).toAffine Q b) :
    ∃ P, traceKernelPointHom E L P = Q := by
  cases Q with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hp =>
    obtain ⟨a,ha⟩ := h false
    obtain ⟨b,hb⟩ := h true
    change algebraMap K L a = x at ha
    change algebraMap K L b = y at hb
    subst x
    subst y
    exact ⟨.some a b ((E.toAffine.map_nonsingular (algebraMap K L).injective a b).mp hp), rfl⟩

end Q484.CrystalFull
