import Q484.JointCrystal.ManyNodeExtraSingle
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


open Q484.Mixed Q484.Signed.Direct
include hb hq period center in
theorem manyNodeExtraRaw (y : Fin d → ZMod N) (a : ℤ) (x : ℂ)
    (ρ : PairIndex I → ℂˣ) [Fintype (PairIndex I)]
    (dir : PairIndex I → Fin d → ℂ) (k : Fin d → ℕ)
    (hρ : (ρ ⟨(i,j.val),j.property⟩ : ℂ) =
      V.value b (lift (orbitMarkedPoint q basis (y ∘ h.symm)))
        (((((columnSplit I N (y ∘ h.symm)).1.1.val : ℂ) * z) +
          Λ (gridPeriodLift h.symm y (.inl i))) / N) r) :
    let t : PairIndex I := ⟨(i,j.val),j.property⟩
    let m := (columnSplit I N (y ∘ h.symm)).1.1.val
    let v := gridPeriodLift h.symm y (.inl i)
    (Complex.exp (η v * w) / V.value b (lift q) (z / N) r ^ m) ^ (-a) *
      finalJetExtraValue h x 0 (torusJet ρ (Pi.single t (-a))
      (fun l => ∑ j, ((Pi.single t (-a) : PairIndex I → ℤ) j : ℂ) * dir j l)) k =
      ZMod.stdAddChar ((a : ZMod N) * y (h.symm (.center t))) *
        ∏ l, ((-(a : ℂ) * dir t l) ^ k l / ((k l).factorial : ℂ)) := by
  intro t m v
  rw [manyNodeExtraSingle]
  unfold t
  rw [hρ,← manyNodeCenterPhase V q basis h i j b z w r lift hb hq period center y a,
    ← mul_assoc,← mul_zpow]
  unfold manyNodeCenterValue m v
  dsimp only
  rw [div_mul_eq_mul_div,mul_comm (Complex.exp _),div_mul_eq_mul_div]
#print axioms manyNodeExtraRaw
end
end Q484.JointCrystal
