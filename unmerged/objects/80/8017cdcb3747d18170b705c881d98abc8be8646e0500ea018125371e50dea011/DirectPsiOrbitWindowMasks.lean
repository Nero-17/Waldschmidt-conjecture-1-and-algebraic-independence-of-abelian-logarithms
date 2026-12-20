import Q484.SignedFull.DirectPsiChainNodeRecv
import Q484.SignedFull.DirectPsiOrbitDenCount
import Q484.SignedFull.DirectPsiDyadicAll
import Q484.SignedFull.DirectPsiOrbitDenHeight
import Q484.SignedFull.DirectPsiOrbitDenWindow
import Q484.SignedFull.DirectPsiOrbitDenLoci
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
theorem psiWindowMasks {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    {V : Type} (ok : (Fin d → ZMod N) → Prop) (vals : (Fin d → ZMod N) → Values (F:=F) (Labels (upperMarks (I:=I))))
    (raw : (Fin d → ZMod N) → V → F)
    (sub : ∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (vals y)) k = raw y j)
    {U R C : ℝ} {q₁ count : ℕ}
    (priced : ChainNodeCostBounds e.symm q U q₁ count R C (receivingPlaces F place) (fun y => ratio (point (ok y) (vals y)))) :
    let recv := receivingPlaces F place
    let pt := fun y => if ok y then raw y else 0
    let budget := C * (1 + Real.log N + ((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ChainNodeBounds e.symm q₁ count R C recv (fun y => ratio (point (ok y) (vals y))) ∧
    0 ≤ budget ∧ ∃ (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N)),
    (∀ (v : ↥recv) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ∀ j, ‖σ (pt y j)‖ ≤ Real.exp U) ∧
    (∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (pt y j)‖ ≤ Real.exp budget) ∧
    (∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N))) ∧
    ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)) := by
  intro recv pt budget
  obtain ⟨bounds,accept,countA,hrec⟩ := psiChainNodeRecvBounds q place priced
  refine ⟨bounds,?_⟩
  obtain ⟨A,B₀,B₁,H₀,_,arch,_,_,_,_,countB,_,archB,_,_,_,_,_,_,_,hA,hAB,_⟩ := bounds
  obtain ⟨bad,bad',eqA,eqB,ha,hb⟩ := psiOrbitDenAccepted e (le_refl q₁) recv accept arch countA countB
  refine ⟨hA.trans hAB,bad,bad',?_,?_,ha,hb⟩
  · intro v y hy σ j
    by_cases ho : ok y
    · obtain ⟨k,he⟩ := sub y ho j
      simp only [pt,if_pos ho,← he]
      exact hrec v y ((eqB v y).mp hy) k
    · simp [pt,ho,(Real.exp_pos _).le]
  · intro v y hy j
    by_cases ho : ok y
    · obtain ⟨k,he⟩ := sub y ho j
      simp only [pt,if_pos ho,← he]
      exact (archB v y ((eqA v y).mp hy) k).trans (Real.exp_le_exp.mpr hAB)
    · simp [pt,ho,(Real.exp_pos _).le]
#print axioms psiWindowMasks
end Q484.Signed.Direct
