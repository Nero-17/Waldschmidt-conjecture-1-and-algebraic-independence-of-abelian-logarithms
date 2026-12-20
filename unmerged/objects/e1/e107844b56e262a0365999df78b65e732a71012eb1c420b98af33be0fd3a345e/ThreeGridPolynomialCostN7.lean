import Q484.MixedSlots.ThreeGridWordCostN7
import Q484.MixedSlots.ThreeGridHorizontalHeightN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open scoped NumberField
private theorem toWordsN7 {I F : Type} [Field F] (t : I →₀ ℕ) (s : Finset I) :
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
set_option maxHeartbeats 2400000 in
theorem threeGridPolynomialCostN7 {F A ι S : Type} [Field F] [NumberField F]
    (z : A → ι × Fin 3 → F) (N D n : ℕ) (hn : 0 < n) (hN : 0 < N)
    (integral : ∀ y i, IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,2)))
    (M : ℝ) (hm : 1 ≤ M) (arch : ∀ (j : F →+* ℂ) y a, ‖j (z y a)‖ ≤ M)
    (Q : S → MvPolynomial (ι × Fin 3) F)
    (hc : ∀ u, C (n:F) * Q u ∈ jetIntegral _ (integralClosure ℤ F).toSubring)
    (hl : ∀ u, (Q u).totalDegree ≤ D)
    (B : ℝ) (hb : 1 ≤ B)
    (mass : ∀ (j : F →+* ℂ) u, simplexMass (MvPolynomial.map j (Q u)) ≤ B) :
    let values := fun u y => eval (z y) (Q u)
    let den := Ideal.span {((n*(12*N^4)^D : ℕ):𝓞 F)}
    let r := fun _ : InfinitePlace F => Real.log (B*M^D)
    den ≠ ⊥ ∧ (∀ u y, IdealClears den (values u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace F) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + D * Real.log ((12*N^4:ℕ):ℝ) + Real.log B + D * Real.log M := by
  classical
  choose l len prod using fun t : (ι × Fin 3) →₀ ℕ => toWordsN7 (F:=F) t t.support
  have h := threeGridWordCostN7 z N D n hn hN integral M hm arch
    (fun u => (Q u).support) (fun u t => (Q u).coeff t) (fun _ t => l t)
    (by
      intro u t _
      rw [← coeff_C_mul]
      exact hc u t)
    (by intro u t ht; rw [len]; exact (le_totalDegree ht).trans (hl u))
    B hb (by
      intro j u
      have h := mass j u
      unfold simplexMass at h
      rw [support_map_of_injective _ j.injective] at h
      simpa only [coeff_map] using h)
  have eq (u : S) (y : A) : eval (z y) (Q u) =
      ∑ t ∈ (Q u).support, (Q u).coeff t * ((l t).map (z y)).prod := by
    conv_lhs => rw [(Q u).as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [eval_monomial,prod]
    rfl
  simp only [eq]
  exact h
#print axioms threeGridPolynomialCostN7
end Q484.ChartPhysical
