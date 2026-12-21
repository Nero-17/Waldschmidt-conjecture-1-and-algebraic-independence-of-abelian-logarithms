import JAB12N5B2
namespace Q484.Tensor
open Module
open scoped Classical
set_option maxHeartbeats 2400000
theorem rankBudgetFloorC19 {Register Shift : Type*}
    {R dim length corr rank : ℕ}
    (theta : Bool → ℕ) (shift : Register → Shift → ℕ)
    (hR : 0 < R)
    (ht : ∀ b : Bool, R ^ 18 * theta b ≤ dim)
    (hs : ∀ r a, R ^ 18 * shift r a ≤ dim)
    (h : ∀ defect : ℕ, (∀ b, theta b ≤ defect) → (∀ r a, shift r a ≤ defect) →
      rank ≤ corr + 3 * R * (length * defect)) :
    R ^ 18 * rank ≤ R ^ 18 * corr + 3 * R * (length * dim) := by
  have hp : 0 < R ^ 18 := pow_pos hR _
  have ht' : ∀ b, theta b ≤ dim / R ^ 18 := by
    intro b
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm]
    exact ht b
  have hs' : ∀ r a, shift r a ≤ dim / R ^ 18 := by
    intro r a
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm]
    exact hs r a
  have hfloor : R ^ 18 * (dim / R ^ 18) ≤ dim := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp le_rfl
  calc
    _ ≤ R ^ 18 * (corr + 3 * R * (length * (dim / R ^ 18))) :=
      Nat.mul_le_mul_left _ (h _ ht' hs')
    _ = R ^ 18 * corr + 3 * R * (length * (R ^ 18 * (dim / R ^ 18))) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfloor)) _

theorem normalizedPhysicalStationC19 {K X Register Shift ι : Type} [Field K] [Fintype X]
    (S : Finset X)
    (theta ideal : Bool → Module.End K (supportBoxAB (K := K) S))
    (shift localShift : Register → Shift → Module.End K (supportBoxAB (K := K) S))
    (I : Finset ι) (w : ι → K) (word : ι → List (Bool ⊕ (Register × Shift)))
    (A B : Module.End K (supportBoxAB (K := K) S))
    (R length dim correction : ℕ) (hR : 0 < R) (hn : I.card ≤ 3*R)
    (hl : ∀ i ∈ I, (word i).length ≤ length)
    (hc : finrank K (LinearMap.range (A-B)) ≤ correction)
    (ht : ∀ b, R^18 * finrank K (LinearMap.range (theta b - ideal b)) ≤ dim)
    (hs : ∀ r a, R^18 * finrank K (LinearMap.range (shift r a - localShift r a)) ≤ dim) :
    let box := supportBoxAB (K := K) S
    R^18 * finrank K (LinearMap.range
      ((A + ∑ i ∈ I, w i • boxWord1712 box theta shift (word i)) -
       (B + ∑ i ∈ I, w i • boxWord1712 box ideal localShift (word i)))) ≤
      R^18 * correction + 3*R*(length*dim) := by
  intro box
  refine rankBudgetFloorC19
    (fun b => finrank K (LinearMap.range (theta b - ideal b)))
    (fun r a => finrank K (LinearMap.range (shift r a - localShift r a)))
    hR ht hs ?_
  intro defect htheta hshift
  exact physicalStationDefectAB S theta ideal shift localShift I w word A B R length defect
    correction hn hl hc htheta hshift
end Q484.Tensor
