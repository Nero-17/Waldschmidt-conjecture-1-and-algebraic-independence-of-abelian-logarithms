import Q484.CrystalFull.JetChange
import Q484.CrystalFull.JetEndpointUnique

namespace Q484.CrystalFull.JetChange
open MvPowerSeries

variable {σ R K : Type*} [CommRing R] {A : Subring R}

theorem endpoint [CommRing K] {φ : A →+* K}
    {X Y b : MvPowerSeries σ R} {X' Y' b' : MvPowerSeries σ K}
    (hx : JetChange A φ X X') (hy : JetChange A φ Y Y') (hb : JetChange A φ b b')
    (v w : σ → A) (c : A)
    (dx : ∀ j, pderiv j X = Y*C (v j : R))
    (dy : ∀ j, pderiv j Y = (6*X^2-C (c : R))*C (v j : R))
    (db : ∀ j, pderiv j b = X*C (v j : R)+C (w j : R)) :
    (∀ j, pderiv j X' = Y'*C (φ (v j))) ∧
    (∀ j, pderiv j Y' = (6*X'^2-C (φ c))*C (φ (v j))) ∧
    (∀ j, pderiv j b' = X'*C (φ (v j))+C (φ (w j))) := by
  refine ⟨fun j => (hx.deriv j).unique ?_, fun j => (hy.deriv j).unique ?_,
    fun j => (hb.deriv j).unique ?_⟩
  · rw [dx]
    exact hy.mul (const (v j))
  · rw [dy, sq, sq]
    exact ((six.mul (hx.mul hx)).sub (const c)).mul (const (v j))
  · rw [db]
    exact (hx.mul (const (v j))).add (const (w j))

theorem endpoint_unique [Field K] [CharZero K] {φ : A →+* K}
    {X Y b : MvPowerSeries σ R} {X' Y' b' : MvPowerSeries σ K}
    (hx : JetChange A φ X X') (hy : JetChange A φ Y Y') (hb : JetChange A φ b b')
    (v w : σ → A) (c : A)
    (dx : ∀ j, pderiv j X = Y*C (v j : R))
    (dy : ∀ j, pderiv j Y = (6*X^2-C (c : R))*C (v j : R))
    (db : ∀ j, pderiv j b = X*C (v j : R)+C (w j : R))
    (U V B : MvPowerSeries σ K)
    (hu : constantCoeff X' = constantCoeff U)
    (hv : constantCoeff Y' = constantCoeff V)
    (hB : constantCoeff b' = constantCoeff B)
    (du : ∀ j, pderiv j U = V*C (φ (v j)))
    (dv : ∀ j, pderiv j V = (6*U^2-C (φ c))*C (φ (v j)))
    (dB : ∀ j, pderiv j B = U*C (φ (v j))+C (φ (w j))) :
    X' = U ∧ Y' = V ∧ b' = B := by
  obtain ⟨dx',dy',db'⟩ := hx.endpoint hy hb v w c dx dy db
  exact jetEndpointUnique (fun j => φ (v j)) (fun j => φ (w j)) (φ c)
    X' Y' b' U V B hu hv hB dx' dy' db' du dv dB

end Q484.CrystalFull.JetChange
