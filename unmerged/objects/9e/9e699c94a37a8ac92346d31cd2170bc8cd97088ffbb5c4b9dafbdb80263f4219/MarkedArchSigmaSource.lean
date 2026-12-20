import Q484.HeightFull.MarkedArchSigma
import Q484.HeightFull.MarkedUnitPointSlope

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {L F B C : Type} [Field L] [Field F] [CharZero F] [Algebra L F] [Algebra L ℂ] [Algebra F ℂ]
    [AddCommGroup B] [AddCommGroup C] {W : WeierstrassCurve.Affine F}
    {S aux X Y ζ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}

def markedArchSigmaSource (g₂ : L) (disc : SlopeDisc S aux X Y ζ ⊤)
    (proj : ℂ →+ C) (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2)
    (aff : B →+ W.Point) (inj : Function.Injective aff)
    (emb' : W.Point →+ C) (log' : W.Point → ℂ)
    (comp : ∀ z, algebraMap F ℂ (algebraMap L F z) = algebraMap L ℂ z)
    (law' : ∀ a, proj (log' a) = emb' a)
    (nz : ∀ a z, proj z = emb' a → a ≠ 0 → S z ≠ 0)
    (hp : ∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z)
    (hy' : ∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) :
    MarkedArchSigmaData (algebraMap F ℂ) (algebraMap L F g₂)
      (fun b => markedX (aff b)) (fun b => markedY (aff b)) S (fun b => log' (aff b)) where
  C := C
  A := aux
  X := X
  Y := Y
  ζ := ζ
  disc := disc
  emb := emb'.comp aff
  proj := proj
  Λ := Λ
  quasi := quasi
  periods := periods
  exactness := exactness
  law b := law' (aff b)
  nz b z h hb := nz (aff b) z h ((map_ne_zero_iff aff inj).mpr hb)
  hp b z h hb := hp (aff b) z h ((map_ne_zero_iff aff inj).mpr hb)
  hy b z h hb := hy' (aff b) z h ((map_ne_zero_iff aff inj).mpr hb)
  ode v hv := by rw [comp]; exact ode v hv

#print axioms markedArchSigmaSource
end
end Q484.HeightFull
