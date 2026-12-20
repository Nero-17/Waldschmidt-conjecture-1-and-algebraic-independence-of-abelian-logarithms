import Q484.HeightComplex.PoleOrbit

namespace Q484.Height
open Q484.Crystal
variable {U H T I : Type} [AddCommGroup U] [AddCommGroup H] [AddCommGroup T]
  [LinearOrder I] {N n : ℕ} [NeZero N]

theorem markedUnitOrbitMultiple (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
    (β : killedBy N H ≃+ ZMod N × ZMod N) (f : Col I (PairIndex I) ≃ Fin n)
    (p : U) (div : N • q = p) (lift : U →+ T)
    (y : Multiplicative (Fin n → ZMod N)) :
    let rows := hpOrbitInput q basis β f.symm
    let m := (columnSplit I N (y.toAdd ∘ f)).1.1.val
    N • lift (rows y).2.1 = m • lift p := by
  intro rows m
  rw [← map_nsmul, ← map_nsmul]
  apply congrArg lift
  have h := orbitMarkedPoint_scale p q div basis 1 (y.toAdd ∘ f)
  rw [one_smul,one_smul] at h
  exact h

#print axioms markedUnitOrbitMultiple
end Q484.Height
