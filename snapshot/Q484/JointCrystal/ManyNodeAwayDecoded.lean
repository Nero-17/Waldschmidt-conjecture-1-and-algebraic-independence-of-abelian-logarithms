import Q484.JointCrystal.ManyNodeAwayWindows
import Q484.JointCrystal.CurveBoxChartBetti
import Q484.JointCrystal.ManyNodeFrameDouble
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.HeightFull Finset Q484.Height.MarkedUnit NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {I A₀ A₁ E F V : Type} [LinearOrder I] [Fintype I] [AddCommGroup A₀] [AddCommGroup A₁]
    [AddCommGroup E] [Field F] [NumberField F]
    {J : I → Type} [∀ i, Fintype (J i)] {d N : ℕ} [NeZero N]
theorem manyNodeAwayDecoded (idx : Fin d ≃ Col I (PairIndex I))
    (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : E →+ (I → A₁))
    (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z))
    (mark : ∀ i, J i → A₁) (aux : ∀ i, J i → Fin 3 → A₁)
    (X₀ : A₀ → F) (X : A₁ → F) (R : FinitePlace F → ℝ)
    (h₀ : ∀ v : FinitePlace F, ManyNodeAwayModel N (fun a => v (X₀ a)) (R v))
    (h : ∀ v : FinitePlace F, ManyNodeAwayModel N (fun a => v (X a)) (R v))
    (f : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → V → F)
    (b : FinitePlace F → ℝ) (recv : Finset (FinitePlace F))
    (bound : ∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let r := y (idx.symm .scalar)
      let dec := curveModelDecode N P₀ Q hQ basis β₀ β (y ∘ idx.symm)
      let z := curveModelMarked N P₀ dec.1
      let a := fun j => (dec.2.1 j).val
      let t := fun j => (dec.2.2 j).val
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • t j = 0) →
      (∀ i, base z i ≠ 0 ∧ v (X (base z i)) ≤ R v) →
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), base z i + w ≠ 0 ∧ v (X (base z i + w)) ≤ R v) →
      (∀ j, t j ≠ 0 ∧ v (X (t j)) ≤ R v) → (∀ j, a j ≠ 0 ∧ v (X₀ (a j)) ≤ R v) →
      ∀ i, v (f r z a t i) ≤ Real.exp (b v)) :
    ∃ bad : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
      (∀ v r, ∑ j, (bad v j r).card ≤ Fintype.card (CurveBoxBlock I) + 15 * ∑ i, Fintype.card (J i)) ∧
      ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y →
        ∀ i, v (manyNodeDoubleRows P₀ Q hQ basis β₀ β idx f y i) ≤ Real.exp (b v) := by
  choose bad cut good using fun v : FinitePlace F =>
    manyNodeAwayWindows idx β₀ β (base Q) mark aux _ _ _ (h₀ v) (h v)
  refine ⟨bad,cut,?_⟩
  intro v hv y hy
  let z := curveModelDecode N P₀ Q hQ basis β₀ β (y ∘ idx.symm)
  obtain ⟨hx,win,mov,fix⟩ := good v y hy
  refine bound v hv y ?_
    (fun j => (z.2.1 j).property) (fun j => (z.2.2 j).property) ?_ ?_ mov fix
  · let t := (columnSplit I N (y ∘ idx.symm)).1
    change N • curveModelMarked N P₀ ((markedCoordinates N P₀ Q hQ).symm (t.1,basis.symm t.2)) = _
    rw [curveModelMarked_coordinates,smul_add,show N • (basis.symm t.2).val = 0 from
      (basis.symm t.2).property,add_zero,smul_comm N t.1.val,hQ]
    rfl
  · simpa only [z,curveBoxBetti_marked idx P₀ Q hQ basis β₀ β β base row] using hx
  · simpa only [z,curveBoxBetti_marked idx P₀ Q hQ basis β₀ β β base row] using win
#print axioms manyNodeAwayDecoded
end Q484.JointCrystal
