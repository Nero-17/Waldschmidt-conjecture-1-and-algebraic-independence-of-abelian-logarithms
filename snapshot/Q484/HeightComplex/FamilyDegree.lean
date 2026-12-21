import Q484.HeightComplex.ChartBudget
import Q484.HeightComplex.FamilyChart

namespace Q484.Height
open ComplexFactor Q484.CompareFull Q484.Scales Filter
variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {n m : ℕ}

def familyDegreeCost (K : I → Type) [∀ i, Fintype (K i)] (d₀ : I → ℕ) : ℕ :=
  modeToricCount K + Fintype.card I * (2 * ∑ i, d₀ i) + 1

theorem familyDegree (d₀ : I → ℕ) (e : AnalyticIndex K ≃ Fin n)
    (M : ℕ) (hM : 1 ≤ M) (hm : m ≤ M) :
    let D := (M+1) * ∑ i, d₀ i
    (∀ i, (M+1)*d₀ i ≤ D) ∧
    ∀ w : BoundedFrequency n m, (∑ i, ∑ j, (modeH w e i j).natAbs) +
      Fintype.card I * D + M ≤ familyDegreeCost K d₀ * M := by
  intro D
  refine ⟨fun i => Nat.mul_le_mul_left _ (Finset.single_le_sum (f := d₀)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)),?_⟩
  intro w
  have hd : D ≤ (2*M) * ∑ i, d₀ i := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ M * modeToricCount K + Fintype.card I * ((2*M) * ∑ i, d₀ i) + M :=
      Nat.add_le_add_right (Nat.add_le_add
        ((modeToricBudget e w).trans (Nat.mul_le_mul_right _ hm))
        (Nat.mul_le_mul_left _ hd)) _
    _ = _ := by unfold familyDegreeCost; ring

#print axioms familyDegree
end Q484.Height
