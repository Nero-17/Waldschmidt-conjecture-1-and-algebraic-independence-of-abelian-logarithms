import Q484.HeightFull.MarkedTransport
import Q484.HeightFull.MarkedUnitMapUnique
import Q484.Height.WeierstrassAction

namespace Q484.HeightFull
open Q484.Height WeierstrassCurve.Affine
open scoped Classical
variable {L K I : Type} [Field L] [CharZero L] [Field K] [CharZero K] [Algebra L K]
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true

theorem rankMilneConjFix (σ : K ≃+* K) (g₂ g₃ : L)
    (points : I → (markedShort g₂ g₃).Point)
    (hg₂ : ∃ a : ℚ, g₂ = algebraMap ℚ L a)
    (hg₃ : ∃ a : ℚ, g₃ = algebraMap ℚ L a)
    (hp : ∀ i, ∃ a b : ℚ, markedX (points i) = algebraMap ℚ L a ∧
      markedY (points i) = algebraMap ℚ L b) :
    ∃ conjugation : Point ((markedShort g₂ g₃).baseChange K) →+
      Point ((markedShort g₂ g₃).baseChange K),
      Function.Injective conjugation ∧
      (∀ y, markedX (conjugation y) = σ (markedX y)) ∧
      (∀ y, markedY (conjugation y) = σ (markedY y)) ∧
      ∀ i, conjugation (weierstrassBasePoint (markedShort g₂ g₃) K (points i)) =
        weierstrassBasePoint (markedShort g₂ g₃) K (points i) := by
  have fix (x : L) (hx : ∃ a : ℚ, x = algebraMap ℚ L a) :
      σ.toRingHom (algebraMap L K x) = algebraMap L K x := by
    obtain ⟨a,rfl⟩ := hx
    rw [← Rat.cast_id a, map_ratCast, map_ratCast, map_ratCast]
  let W := ((markedShort g₂ g₃).baseChange K).toAffine
  have hw : (W.map σ.toRingHom).toAffine = W := by
    change ((((markedShort g₂ g₃).map (algebraMap L K)).toAffine).map σ.toRingHom).toAffine =
      ((markedShort g₂ g₃).map (algebraMap L K)).toAffine
    rw [markedShort_map,markedShort_map,fix _ hg₂,fix _ hg₃]
  let c := (markedTransport hw).toAddMonoidHom.comp (abscissaPoint W σ.toRingHom)
  have inj : Function.Injective c :=
    (markedTransport hw).injective.comp (abscissaPoint_injective W σ.toRingHom)
  have cx (y : W.Point) : markedX (c y) = σ (markedX y) := by
    change markedX (markedTransport hw _) = _
    rw [markedTransport_x,markedX_eq_affineCoords,markedX_eq_affineCoords]
    exact abscissaPoint_coords W σ.toRingHom y
  have cy (y : W.Point) : markedY (c y) = σ (markedY y) := by
    change markedY (markedTransport hw _) = _
    rw [markedTransport_y]
    cases y with
    | zero => exact (map_zero σ).symm
    | some x y h =>
      change 2 * σ y = σ (2*y)
      rw [map_mul,map_ofNat]
  refine ⟨c,inj,cx,cy,?_⟩
  intro i
  obtain ⟨a,b,hx,hy⟩ := hp i
  have bx : markedX (weierstrassBasePoint (markedShort g₂ g₃) K (points i)) =
      algebraMap L K (markedX (points i)) := by
    cases points i with
    | zero => exact (map_zero _).symm
    | some x y h => rfl
  have by' : markedY (weierstrassBasePoint (markedShort g₂ g₃) K (points i)) =
      algebraMap L K (markedY (points i)) := by
    cases points i with
    | zero => exact (map_zero _).symm
    | some x y h =>
      change 2 * algebraMap L K y = algebraMap L K (2*y)
      rw [map_mul,map_ofNat]
  apply markedPoint_unique two_ne_zero
  · exact map_eq_zero_iff c inj
  · rw [cx,bx]
    exact fix _ ⟨a,hx⟩
  · rw [cy,by']
    exact fix _ ⟨b,hy⟩
#print axioms rankMilneConjFix
end Q484.HeightFull
