import Q484.HeightFull.GridNaturalCenter
import Q484.JointCrystal.ManyNodeAllFrequency
import Q484.JointCrystal.ManyNodeJetOrder
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Height.PointBiextension Q484.Height.ComplexFactor
open Q484.Smooth Q484.Arch Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {A C L U I : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
    [AddCommGroup U] [LinearOrder I] {N d : ℕ} [NeZero N]
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
    (V : D.Coordinates ι u Λ η)
    (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
    (h : Fin d ≃ Col I (PairIndex I)) (i : I) (j : upperMarks i)
    (b : A) (z w r : ℂ) (lift : U →+ D.H b)
    (hb : ι b = u r) (hq : ι (D.π b (lift q)) = u (z / N))
    (period : ∀ (x : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        ι (D.π b (lift (basis.symm x).val)) = u (Λ v / N))
    (center : ∀ (x : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      V.value b (lift (basis.symm x).val) (Λ v / N) r =
        Complex.exp (-(η v * w) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N)))

def manyNodeCenterValue (y : Fin d → ZMod N) : ℂ :=
  let m := (columnSplit I N (y ∘ h.symm)).1
  let v := gridPeriodLift h.symm y (.inl i)
  V.value b (lift (orbitMarkedPoint q basis (y ∘ h.symm))) (((m.1.val : ℂ) * z + Λ v) / N) r /
    V.value b (lift q) (z / N) r ^ m.1.val * Complex.exp (η v * w)

include hb hq period center in
theorem manyNodeCenterPhase (y : Fin d → ZMod N) (a : ℤ) :
    (manyNodeCenterValue V q basis h i b z w r lift y) ^ (-a) =
      ZMod.stdAddChar ((a : ZMod N) * y (h.symm (.center ⟨(i,j.val),j.property⟩))) := by
  have nz : V.value b (lift q) (z / N) r ≠ 0 := by
    have e := V.first b (lift q) (-(lift q)) (z/N) (-(z/N)) r hb hq
      (by rw [map_neg,map_neg,hq,map_neg])
    rw [add_neg_cancel,add_neg_cancel,V.origin _ _ hb] at e
    exact left_ne_zero_of_mul (e.symm.trans_ne one_ne_zero)
  unfold manyNodeCenterValue
  dsimp only
  rw [gridNaturalCenter V q basis h.symm i j b z w r lift hb hq period center y,
    mul_div_cancel_left₀ _ (pow_ne_zero _ nz),← Complex.exp_add]
  let t := y (h.symm (.center ⟨(i,j.val),j.property⟩))
  have ch : Complex.exp (((-t).val : ℂ) * (2 * Real.pi * Complex.I / N)) = ZMod.stdAddChar (-t) := by
    rw [show ((-t).val : ℂ) * (2 * Real.pi * Complex.I / N) =
      2 * Real.pi * Complex.I * ((-t).val : ℂ) / N by ring,
      ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  rw [neg_add_cancel_comm]
  change Complex.exp (((-t).val : ℂ) * (2 * Real.pi * Complex.I / N)) ^ (-a) = ZMod.stdAddChar ((a : ZMod N) * t)
  rw [ch,← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul,Int.cast_neg,neg_mul_neg]
end
end Q484.JointCrystal
