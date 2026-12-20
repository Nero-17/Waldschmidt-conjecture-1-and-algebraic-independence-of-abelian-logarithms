import Q484.MixedFull.ProductJetEnvelope
import Q484.MixedSlots.ThreeGridManyRateN6
import Q484.MixedSlots.ThreeGridZeroTrimN7

namespace Q484.MixedSlots
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.ChartPhysical MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem threeGridZeroRawEnvelopeN7 {K L Ω G ι V : Type} [Field K] [NumberField K]
    [Field L] [Algebra L K] [Fintype ι] [Fintype V] [DecidableEq G]
    {d : ℕ} (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L) (values : G → ι × Fin 3 → K)
    (cost limit : ℝ) :
    let p := fun t a => threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a
    let value := fun y t a m => eval₂Hom (algebraMap L K) (values y) ((p t a).coeff m)
    let raw := fun t => productJet J (fun y a =>
      MvPolynomial.map (eval₂Hom (algebraMap L K) (values y)) (p t a))
    jointEnvelope (K:=K) (fun z => ∃ y t a, (∑ l, a l) ≤ J ∧ ∃ m, value y t a m = z) cost →
    (∀ (σ : K →+* ℂ) y t a, (∑ l, a l) ≤ J → ∀ m, ‖σ (value y t a m)‖ ≤ (2:ℝ)^limit) →
    jointEnvelope (K:=K) (fun z => ∃ t i j m, (raw t i j).coeff m = z) cost ∧
      ∀ t (σ : K →+* ℂ) i j m, ‖σ ((raw t i j).coeff m)‖ ≤ (2:ℝ)^limit := by
  intro p value raw joint bound
  have small (i j : JetIndex d J × G) : (∑ l, (i.1.val - j.1.val) l) ≤ J := by
    refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
    exact (Nat.le_succ _).trans i.1.property
  constructor
  · apply jointWithZero joint
    rintro _ ⟨t,i,j,m,rfl⟩
    simp only [raw, productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    by_cases hij : i.2 = (1 : Equiv.Perm G) j.2 ∧ j.1.val ≤ i.1.val
    · simp only [hij, ↓reduceIte, coeff_map]
      exact Or.inr ⟨j.2,t,_,small i j,m,rfl⟩
    · simp only [hij, ↓reduceIte]
      simp
  · intro t σ i j m
    simp only [raw, productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    by_cases hij : i.2 = (1 : Equiv.Perm G) j.2 ∧ j.1.val ≤ i.1.val
    · simp only [hij, ↓reduceIte, coeff_map]
      exact bound σ j.2 t _ (small i j) m
    · simp only [hij, ↓reduceIte]
      simpa using (show (0:ℝ) ≤ (2:ℝ)^limit by positivity)

#print axioms threeGridZeroRawEnvelopeN7
end Q484.MixedSlots


