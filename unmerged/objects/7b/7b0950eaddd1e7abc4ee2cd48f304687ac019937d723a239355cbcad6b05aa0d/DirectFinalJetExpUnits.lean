import Mathlib

namespace Q484.Signed.Direct
open Multiplicative
noncomputable section
variable {n : ℕ} {K : Type*} [Field K]
    (e : (Fin n → K) → MvPowerSeries (Fin n) K) (h0 : e 0 = 1)
    (ha : ∀ v w, e (v + w) = e v * e w)

def finalJetExpUnit : Multiplicative (Fin n → K) →* (MvPowerSeries (Fin n) K)ˣ where
  toFun v := ⟨e v.toAdd, e (-v.toAdd),
    by rw [← ha,add_neg_cancel,h0], by rw [← ha,neg_add_cancel,h0]⟩
  map_one' := Units.ext h0
  map_mul' v w := Units.ext (ha v.toAdd w.toAdd)

theorem finalJetExpUnit_val (v : Fin n → K) :
    (finalJetExpUnit e h0 ha (ofAdd v) : MvPowerSeries (Fin n) K) = e v := rfl

theorem finalJetExpUnit_prod {J : Type*} [Fintype J] (v : J → Fin n → K) (a : J → ℤ) :
    (∏ j, (finalJetExpUnit e h0 ha (ofAdd (v j))) ^ (a j)) =
      finalJetExpUnit e h0 ha (ofAdd (∑ j, a j • v j)) := by
  simp only [← map_zpow, ← map_prod]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

#print axioms finalJetExpUnit_prod
end
end Q484.Signed.Direct
