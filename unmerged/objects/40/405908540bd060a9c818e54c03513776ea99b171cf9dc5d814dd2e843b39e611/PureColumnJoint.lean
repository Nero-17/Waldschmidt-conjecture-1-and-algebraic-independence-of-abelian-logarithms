import Q484.QuantFull.RootJetJoint
import Q484.QuantFull.PureColumn
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.Readout Q484.Main Q484.Local Q484.CompareFull NumberField
variable {n dim l N m : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {K F : Type} [Field K] [Field F] [Algebra K F] {A : AbelianVariety K} {E : VectorExtension A}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)

theorem pureColumnValue_pow (y : FullGrid (Fin n ⊕ T) N) (p : Fin dim × T) :
    (pureColumnValue e label y p : F)^N = 1 :=
  gridRoot_pow label (y.1, y.2.2 (e p.1), y.2.2) p.2

theorem pureColumnWeight_real (w : BoundedFrequency l m) (i : Fin l) :
    |(pureColumnWeight e ιe w i : ℝ)| ≤ (m : ℝ) := by
  exact_mod_cast pureColumnWeight_abs e ιe w i

theorem pureColumnJoint [NumberField F] (m J : ℕ) :
    jointEnvelope (K := F) (fun z => ∃ u : BoundedFrequency l m, ∃ x k, (∑ i, k i) ≤ J ∧
      torusJet (pureColumnValue e label x) (pureColumnFreq e ιe u)
        (fun i => (pureColumnWeight e ιe u i : F)) k = z)
      (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) :=
  rootJetJoint J (pureColumnValue e label) (pureColumnFreq e ιe) (pureColumnWeight e ιe)
    (NeZero.pos N) (pureColumnValue_pow e label) (pureColumnWeight_real e ιe)

#print axioms pureColumnJoint
end Q484.QuantTheta

