import Q484.SignedFull.DirectPsiOrbitDenAway
namespace Q484.Signed.Direct
open Q484.Height.ComplexFactor Q484.Height Q484.Height.MarkedProjection Q484.Crystal Q484.Local Q484.Smooth
open Q484.JointCrystal Q484.Upper NumberField Finset
open scoped Classical NumberField
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
variable {I F V : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Grid" => (Fin d → ZMod N)
theorem psiOrbitChainIdeals (e : Fin d ≃ Col I (PairIndex I))
    (ok : Grid → Prop) (a : Grid → Values (F:=F) Lab) (raw : Grid → V → F)
    (sub : ∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (a y)) k = raw y j)
    (recv : Finset (FinitePlace F)) (acceptedBad : FinitePlace F → Finset Grid)
    (q count : ℕ) (x C : ℝ)
    (bounds : ChainNodeBounds e.symm q count x C recv (fun y => ratio (point (ok y) (a y)))) :
    let pt := fun y => if ok y then raw y else 0
    let budget := C * (1 + Real.log N + ((⌈x^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ∃ (locus : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
      (bad : FinitePlace F → Finset Grid) (D : Grid → Ideal (𝓞 F)) (L : Ideal (𝓞 F)),
      (∀ v ∉ recv, ∀ r, ∑ b, (locus v b r).card ≤ count) ∧
      (∀ v ∈ recv, bad v = acceptedBad v) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v ↔ curveBoxChartKeep e (locus v) y) ∧
      (∀ y, D y ≠ ⊥) ∧ L ≠ ⊥ ∧ (∀ y j, IdealClears (D y) (pt y j)) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (D y) ≤
        emultiplicity v.maximalIdeal.asIdeal L) ∧
      (∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) budget) ∧
      (∀ y, normalizedLogNorm (D y) ≤ budget) ∧ normalizedLogNorm L ≤ budget + Real.log N := by
  intro pt budget
  obtain ⟨A,B₀,B₁,H,accept,arch,locus,b₀,b₁,_,_,height,_,card,cost₀,cost₁,_,away,_,hb₁,
    _,_,price,_,hH⟩ := bounds
  have pos : 0 ≤ B₀ := by simpa [coefficientCost] using cost₀ ∅
  let keep := fun v => curveBoxChartKeep (N:=N) e (locus v)
  obtain ⟨D,L,hD,hL,nD,nL,clear,ord,env⟩ := psiOrbitAwayIdeals ok a raw sub recv keep
    b₁ B₁ H height cost₁ away hb₁
  let bad := fun v => if v ∈ recv then acceptedBad v else univ.filter fun y => ¬ keep v y
  have equiv (v) (hv : v ∉ recv) (y) : y ∉ bad v ↔ keep v y := by simp [bad,hv]
  refine ⟨locus,bad,D,L,card,fun v hv => if_pos hv,equiv,hD,hL,clear,
    fun v hv y hy => ord v hv y ((equiv v hv y).mp hy),?_,fun y => (nD y).trans hH,?_⟩
  · exact fun y => (env y).mono (fun _ hz => hz) hH
  · exact nL.trans ((le_add_of_nonneg_left pos).trans price)
#print axioms psiOrbitChainIdeals
end Q484.Signed.Direct

