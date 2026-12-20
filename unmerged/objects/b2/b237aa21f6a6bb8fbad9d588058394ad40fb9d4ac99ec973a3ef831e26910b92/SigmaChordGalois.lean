import Q484.HeightFull.SigmaChordFormula
import Q484.HeightFull.GalMatch
open scoped NumberField
namespace Q484.Height

open Q484.HeightGrid
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra L ℂ]
    (g : L ≃ₐ[K] L) {S A X Y ζ : ℂ → ℂ}

theorem coverSlope_galois {u v u' v' : ℂ}
    (hu : GalMatch g (X u) (X u') ∧ GalMatch g (Y u) (Y u') ∧
      GalMatch g (deriv Y u) (deriv Y u'))
    (hv : GalMatch g (X v) (X v') ∧ GalMatch g (Y v) (Y v') ∧
      GalMatch g (deriv Y v) (deriv Y v')) :
    GalMatch g (coverSlope X Y u v) (coverSlope X Y u' v') := by
  unfold coverSlope
  by_cases he : X u = X v
  · rw [if_pos he, if_pos ((hu.1.eq_iff hv.1).mp he)]
    exact hv.2.2.div ((GalMatch.two g).mul hv.2.1)
  · rw [if_neg he, if_neg (mt (hu.1.eq_iff hv.1).mpr he)]
    exact (hu.2.1.sub hv.2.1).div ((GalMatch.two g).mul (hu.1.sub hv.1))

theorem sigmaMultiply_galois (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (z v w z' v' w' : ℂ)
    (sz : S z ≠ 0) (sv : S v ≠ 0) (sw : S w ≠ 0)
    (szv : S (z+v) ≠ 0) (svw : S (v+w) ≠ 0) (szw : S (z+w) ≠ 0)
    (szvw : S (z+v+w) ≠ 0)
    (sz' : S z' ≠ 0) (sv' : S v' ≠ 0) (sw' : S w' ≠ 0)
    (szv' : S (z'+v') ≠ 0) (svw' : S (v'+w') ≠ 0) (szw' : S (z'+w') ≠ 0)
    (szvw' : S (z'+v'+w') ≠ 0)
    (hz : GalMatch g (X z) (X z') ∧ GalMatch g (Y z) (Y z') ∧
      GalMatch g (deriv Y z) (deriv Y z'))
    (hv : GalMatch g (X v) (X v') ∧ GalMatch g (Y v) (Y v') ∧
      GalMatch g (deriv Y v) (deriv Y v'))
    (hw : GalMatch g (X w) (X w') ∧ GalMatch g (Y w) (Y w') ∧
      GalMatch g (deriv Y w) (deriv Y w'))
    (hzv : GalMatch g (X (z+v)) (X (z'+v')) ∧ GalMatch g (Y (z+v)) (Y (z'+v')) ∧
      GalMatch g (deriv Y (z+v)) (deriv Y (z'+v'))) :
    GalMatch g (sigmaMultiply S z v w) (sigmaMultiply S z' v' w') := by
  have h := (coverSlope_galois g hz hv).neg.sub (coverSlope_galois g hzv hw)
  rw [← sigmaMultiply_slopes d simple z v w sz sv sw szv svw szw szvw,
    ← sigmaMultiply_slopes d simple z' v' w' sz' sv' sw' szv' svw' szw' szvw'] at h
  simpa only [inv_inv] using h.inv

end Q484.Height
