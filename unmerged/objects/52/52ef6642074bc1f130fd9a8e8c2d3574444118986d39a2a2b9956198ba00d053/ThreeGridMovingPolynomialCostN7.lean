import Q484.MixedSlots.ThreeGridMovingCostN7
import Q484.CrystalFull.JetHeightManyExtension
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open scoped NumberField
private theorem toMovingWordsN7 {I F : Type} [Field F] (t : I →₀ ℕ) (s : Finset I) :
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
set_option maxHeartbeats 2600000
theorem threeGridMovingPolynomialCostN7 {F A ι S : Type} [Field F] [NumberField F]
    (z : A → ι × Fin 3 → F) (D : ℕ) (Q : Ideal (𝓞 F)) (X : A → Ideal (𝓞 F))
    (hQ : Q ≠ ⊥) (hX : ∀ y, X y ≠ ⊥) (hz : ∀ y i, IdealClears (X y) (z y i))
    (M : A → InfinitePlace F → ℝ) (hm : ∀ y v, 1 ≤ M y v)
    (arch : ∀ (v : InfinitePlace F) y a, ‖v.embedding (z y a)‖ ≤ M y v)
    (P : S → MvPolynomial (ι × Fin 3) F)
    (hc : ∀ u t, t ∈ (P u).support → IdealClears Q ((P u).coeff t))
    (hl : ∀ u, (P u).totalDegree ≤ D)
    (B : InfinitePlace F → ℝ) (hb : ∀ v, 1 ≤ B v)
    (mass : ∀ (v : InfinitePlace F) u, simplexMass (MvPolynomial.map v.embedding (P u)) ≤ B v)
    (H : ℝ) (price : ∀ y, normalizedLogNorm Q + D * normalizedLogNorm (X y) +
      coefficientCost ∅ (fun _ => 0) (fun v => Real.log (B v) + D * Real.log (M y v)) ≤ H) :
    let values := fun u y => eval (z y) (P u)
    let den := fun y => Q * X y^D
    let r := fun y v => Real.log (B v) + D * Real.log (M y v)
    (∀ y, den y ≠ ⊥) ∧ (∀ u y, IdealClears (den y) (values u y)) ∧
    (∀ y v, 0 ≤ r y v) ∧ (∀ (v : InfinitePlace F) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r y v)) ∧
    ∀ y, normalizedLogNorm (den y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H := by
  classical
  choose l len prod using fun t : (ι × Fin 3) →₀ ℕ => toMovingWordsN7 (F:=F) t t.support
  have h := threeGridMovingCostN7 z D Q X hQ hX hz M hm arch
    (fun u => (P u).support) (fun u t => (P u).coeff t) (fun _ t => l t) hc
    (by intro u t ht; rw [len]; exact (le_totalDegree ht).trans (hl u))
    B hb (by
      intro v u
      have h := mass v u
      unfold simplexMass at h
      rw [support_map_of_injective _ v.embedding.injective] at h
      simpa only [coeff_map] using h) H price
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
#print axioms threeGridMovingPolynomialCostN7
end Q484.ChartPhysical

