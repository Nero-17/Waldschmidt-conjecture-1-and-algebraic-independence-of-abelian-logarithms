import Q484.HeightFull.PointCoordinates
import Q484.HeightFull.GridPeriodLog
import Q484.HeightComplex.PoleOrbit

namespace Q484.Height.PointBiextension
open Q484.Crystal Q484.Mixed ComplexFactor
set_option maxHeartbeats 1600000
variable {A C L U I : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
    [AddCommGroup U] [LinearOrder I] {N n : ℕ} [NeZero N]
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}

theorem gridNaturalCenter (V : D.Coordinates ι u Λ η)
    (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
    (f : Col I (PairIndex I) ≃ Fin n) (i : I) (j : upperMarks i)
    (b : A) (z w r : ℂ) (lift : U →+ D.H b)
    (hb : ι b = u r) (hq : ι (D.π b (lift q)) = u (z / N))
    (period : ∀ (x : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        ι (D.π b (lift (basis.symm x).val)) = u (Λ v / N))
    (center : ∀ (x : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      V.value b (lift (basis.symm x).val) (Λ v / N) r =
        Complex.exp (-(η v * w) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N))) (y : Fin n → ZMod N) :
    let m := (columnSplit I N (y ∘ f)).1
    let v := gridPeriodLift f y (.inl i)
    V.value b (lift (orbitMarkedPoint q basis (y ∘ f))) (((m.1.val : ℂ) * z + Λ v) / N) r =
      V.value b (lift q) (z / N) r ^ m.1.val *
        Complex.exp (-(η v * w) + ((m.2.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N)) := by
  intro m v
  have hv : ((v.1 : ZMod N),(v.2 : ZMod N)) = m.2.1 i := gridPeriodLift_mod f y (.inl i)
  have hz : ((m.1.val : ℂ) * z + Λ v) / N = m.1.val • (z / N) + Λ v / N := by
    rw [add_div,mul_div_assoc,nsmul_eq_mul]
  change V.value b (lift (m.1.val • q + (basis.symm m.2).val)) _ _ = _
  rw [hz,map_add,map_nsmul,V.first _ _ _ _ _ _ hb
    (by rw [map_nsmul,map_nsmul,hq,map_nsmul]) (period _ _ hv),
    first_power V _ b (lift q) _ _ hb hq, center m.2 v hv]
#print axioms gridNaturalCenter
end Q484.Height.PointBiextension
