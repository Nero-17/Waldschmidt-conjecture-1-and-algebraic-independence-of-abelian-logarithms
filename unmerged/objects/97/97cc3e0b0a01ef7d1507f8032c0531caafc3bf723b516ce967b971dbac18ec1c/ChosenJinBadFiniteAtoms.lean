import Q484.HeightFull.ChosenJinBadFinite
import Q484.JointCrystal.Entry75JinShiftedDeleted
import Q484.JointCrystal.CurveBoxChartDecode
namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.JointCrystal Q484.Crystal Q484.Upper
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem chosenJinBadFiniteAtoms {K F E I : Type} [Field K] [NormedField F] [CharZero F]
    [Algebra K F] [DecidableEq F] [LinearOrder I] [Fintype I] [AddCommGroup E]
    (W : Bool → WeierstrassCurve.Affine K) (B : Bool → Type) [∀ b, AddCommGroup (B b)]
    {N d : ℕ} [NeZero N] (β : ∀ b, killedBy N (B b) ≃+ ZMod N × ZMod N)
    (φ : ∀ b, B b ≃+ ((W b).baseChange F).Point) (idx : Fin d ≃ Col I (PairIndex I))
    (p : ℕ) (P Q : E) (hQ : N • Q = P) (basis : killedBy N E ≃+ TorsionCoords I N)
    (π : I → E →+ B true)
    (proj : ∀ z : killedBy N E, ∀ i, π i z.val = ((β true).symm ((basis z).1 i)).val)
    (M : I → B true) (mark : ∀ i : I, upperMarks i → B true)
    (hm : ∀ i j, mark i j = M j.val)
    (vec : ZMod N → E → (Fin 2 → B false) → (Fin 2 → B true) → I ⊕ (Bool × Fin 2) → F)
    (tor : ZMod N → E → (Fin 2 → B false) → (Fin 2 → B true) → ∀ i, Labels (upperMarks (I:=I)) i → F)
    (y : Multiplicative (Fin d → ZMod N))
    (hy : curveBoxPointKeep idx (β false) (β true) (fun i => π i Q) M y.toAdd) :
    let base := fun z i => π i z
    let keep := manyNodeDoubleRows P Q hQ basis (β false) (β true) idx (manyNodeDoubleGood base mark)
    let vals := manyNodeDoubleRows P Q hQ basis (β false) (β true) idx
      (manyNodeDoublePhysical (W false) (W true) base mark (φ false) (φ true) vec tor)
    let pure := entry75JinAtomicPure (fun b => (W b).baseChange F) B β φ idx p (fun i => π i Q)
    keep y.toAdd ∧ ∀ j, ∃ k, pure y j = (p:F)^3 * ratio (point (keep y.toAdd) (vals y.toAdd)) k := by
  intro base keep vals pure
  have h := (curveBoxDecode_keep P Q hQ idx basis (β false) (β true) π proj M y.toAdd).mp hy
  have good : keep y.toAdd := by
    refine ⟨?_,h.2.2,h.2.1⟩
    intro i
    refine ⟨fun he => h.1 i (Finset.mem_insert.mpr (.inl he)),?_⟩
    intro j
    rw [hm]
    exact ⟨fun he => h.1 i (Finset.mem_insert.mpr (.inr (Finset.mem_union.mpr
        (.inl (Finset.mem_image.mpr ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩,he.symm⟩))))),
      fun he => h.1 i (Finset.mem_insert.mpr (.inr (Finset.mem_union.mpr
        (.inr (Finset.mem_image.mpr ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩,he.symm⟩)))))⟩
  have eq (i) : ratio (point (keep y.toAdd) (vals y.toAdd)) (w _ i) = (vals y.toAdd).W i := by
    simp [ratio,point,denom,w,good,coord]
  have hx (b) (a : ((W b).baseChange F).Point) : markedX a = gridAffineX (W b) a := by
    cases a <;> rfl
  refine ⟨good,?_⟩
  rintro (i|j|j)
  · refine ⟨w _ (.inl i),?_⟩
    rw [eq]
    apply congrArg ((p:F)^3 * ·)
    change markedX (φ true (curveBoxMarkedPoint (β true) (fun i => π i Q) i _ _)) = _
    rw [← curveBoxDecode_marked P Q hQ idx basis (β false) (β true) π proj y.toAdd i]
    exact hx true _
  · refine ⟨w _ (.inr (true,j)),?_⟩
    rw [eq]
    exact congrArg ((p:F)^3 * ·) (hx true _)
  · refine ⟨w _ (.inr (false,j)),?_⟩
    rw [eq]
    exact congrArg ((p:F)^3 * ·) (hx false _)
#print axioms chosenJinBadFiniteAtoms
end Q484.HeightGrid
