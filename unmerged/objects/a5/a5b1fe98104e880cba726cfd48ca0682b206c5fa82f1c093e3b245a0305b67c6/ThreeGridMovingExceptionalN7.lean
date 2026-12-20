import Q484.MixedSlots.ThreeGridMovingLocalN7
import Q484.MixedSlots.ThreeGridMovingCostN7
import Q484.CrystalFull.JetHeightManyExtension
namespace Q484.ChartPhysical
open IsDedekindDomain Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open scoped NumberField
private theorem toExceptionalWordsN7 {I F : Type} [Field F] (t : I →₀ ℕ) (s : Finset I) :
    ∃ l : List I, l.length = ∑ i ∈ s, t i ∧
      ∀ z : I → F, (l.map z).prod = ∏ i ∈ s, z i ^ t i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨l,hl,hp⟩ := ih
    refine ⟨List.replicate (t a) a ++ l,by simp [ha,hl],?_⟩
    intro z
    simp [ha,hp]
set_option maxHeartbeats 2200000
theorem threeGridMovingExceptionalN7 {F A ι S : Type} [Field F] [NumberField F]
    (z : A → ι × Fin 3 → F) (D : ℕ) (Q J : Ideal (𝓞 F)) (X : A → Ideal (𝓞 F))
    (hQ : Q ≠ ⊥) (hX : ∀ y, X y ≠ ⊥)
    (P : S → MvPolynomial (ι × Fin 3) F)
    (hc : ∀ u t, t ∈ (P u).support → IdealClears Q ((P u).coeff t))
    (hl : ∀ u, (P u).totalDegree ≤ D)
    (recv : Set (FinitePlace F)) (exc : FinitePlace F → Finset A)
    (good : ∀ v ∉ recv, ∀ y, y ∉ exc v → ∃ a : 𝓞 F,
      v.maximalIdeal.intValuation a = 1 ∧
      ∀ i, IdealClears J (algebraMap (𝓞 F) F a * z y i)) :
    let values := fun u y => eval (z y) (P u)
    let rowDen := fun y => maximalDen (fun u => values u y)
    ∀ (r : A → InfinitePlace F → ℝ) (H : ℝ),
    (∀ u y, IdealClears (Q * X y^D) (values u y)) →
    (∀ y, normalizedLogNorm (Q * X y^D) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H) →
    (∀ y, rowDen y ≠ ⊥) ∧ (∀ u y, IdealClears (rowDen y) (values u y)) ∧
    (∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H) ∧
    ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ n : ℕ,
      rowDen y ≤ v.maximalIdeal.asIdeal ^ n → Q * J^D ≤ v.maximalIdeal.asIdeal ^ n := by
  classical
  choose l len prod using fun t : (ι × Fin 3) →₀ ℕ => toExceptionalWordsN7 (F:=F) t t.support
  have h := threeGridMovingLocalN7 z D Q J X hQ hX
    (fun u => (P u).support) (fun u t => (P u).coeff t) (fun _ t => l t) hc
    (by intro u t ht; rw [len]; exact (le_totalDegree ht).trans (hl u)) recv exc good
  have eq (u : S) (y : A) : eval (z y) (P u) =
      ∑ t ∈ (P u).support, (P u).coeff t * ((l t).map (z y)).prod := by
    conv_lhs => rw [(P u).as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [eval_monomial,prod]
    rfl
  simp only [eq]
  exact h
#print axioms threeGridMovingExceptionalN7
end Q484.ChartPhysical


