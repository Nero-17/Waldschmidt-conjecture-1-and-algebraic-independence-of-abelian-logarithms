import Q484.JointCrystal.ManyNodeCenterPhase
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

local notation "G" => Multiplicative (Fin d → ZMod N)
include hb hq period center in
theorem manyNodeCenterJet (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (dir : Matrix (Fin d) (Fin d) ℂ) (t : Fin d → ℤ) (J : ℕ) :
    let l := h.symm (.center ⟨(i,j.val),j.property⟩)
    let c := stationJetCoeff (fun x : Fin d → ZMod N =>
      manyNodeCenterValue V q basis h i b z w r lift (curveBoxTransport M hM x) ^ (-(t l)))
        (fun _ => manyNodeAxisFlow dir t l)
    shiftedJet (jetIndices d J) (manyNodeJetOrder J (Multiplicative.toAdd : G ≃ _)
      Multiplicative.toAdd.bijective) 1 c =
    globalShiftLetter J (manyNodeAxisPhase M hM t l) (manyNodeAxisFlow dir t l) := by
  intro l c
  apply manyNodeShiftLetter
  intro y
  funext k
  simp only [c,stationJetCoeff,manyNodeAxisPhase]
  rw [manyNodeCenterPhase V q basis h i j b z w r lift hb hq period center]
#print axioms manyNodeCenterJet
end
end Q484.JointCrystal
