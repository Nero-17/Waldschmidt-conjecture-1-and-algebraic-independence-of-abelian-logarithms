import Q484.Unnumbered20.IntegerJoint

namespace Q484.Unnumbered20
open NumberField MvPolynomial Q484.Local

theorem discIntegerShift {F V R I : Type*} [Field F] [NumberField F] {n : ℕ}
    (places : Finset V) (shift : V → R → Matrix I I (MvPolynomial (Fin n) F))
    (S M : ℝ) (hM : 1 ≤ M)
    (hd : ∀ v ∈ places, ∀ r i j, ((shift v r i j).totalDegree : ℝ) ≤ S)
    (ha : ∀ (w : InfinitePlace F), ∀ v ∈ places, ∀ r i j a,
      ‖w.embedding ((shift v r i j).coeff a)‖ ≤ Real.exp S)
    (hc : jointEnvelope (fun y => ∃ v : ↥places, ∃ r i j a, (shift v.val r i j).coeff a = y) S) :
    let d := ⌈S⌉₊
    let family := fun y : F => ∃ (z : Fin n → ℤ), (∀ i, |(z i : ℝ)| ≤ M) ∧
      ∃ v : ↥places, ∃ r i j, eval (fun i => (z i : F)) (shift v.val r i j) = y
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ (v : FinitePlace F) y, family y → v y ≤ Real.exp (f v)) ∧
      (∀ (w : InfinitePlace F) y, family y →
        ‖w.embedding y‖ ≤ Real.exp (S + d * Real.log M + n * Real.log ((d : ℝ) + 1))) ∧
      (∀ q, coefficientCost q f (fun _ => 0) +
        (S + d * Real.log M + n * Real.log ((d : ℝ) + 1)) ≤
        2*S + d * Real.log M + n * Real.log ((d : ℝ) + 1)) ∧
      jointEnvelope family (S + d * Real.log M + n * Real.log ((d : ℝ) + 1)) := by
  intro d family
  have hS : 0 ≤ S := by
    obtain ⟨f,a,_,ha',_,_,cost⟩ := hc
    refine le_trans ?_ (cost ∅)
    simp only [coefficientCost, Finset.sum_empty, zero_add]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (ha' w)
  let P := fun t : ↥places × R × I × I => shift t.1.val t.2.1 t.2.2.1 t.2.2.2
  have H := discIntegerJoint P S M hS hM
    (fun t => hd _ t.1.property _ _ _) (fun w t => ha w _ t.1.property _ _ _)
    (by simpa only [P, Prod.exists] using hc)
  simp only [P, Prod.exists] at H
  obtain ⟨f,hf,cf,vf,va,env⟩ := H
  refine ⟨f,hf,vf,va,?_,env⟩
  intro q
  linarith [cf q]

#print axioms discIntegerShift
end Q484.Unnumbered20
