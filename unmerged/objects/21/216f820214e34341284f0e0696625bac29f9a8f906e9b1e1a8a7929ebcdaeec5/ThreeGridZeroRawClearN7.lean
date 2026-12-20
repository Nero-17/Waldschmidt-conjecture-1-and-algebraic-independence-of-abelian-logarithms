import Q484.MixedSlots.ThreeGridZeroRawTransferN7
import Q484.Smooth.Ideal

namespace Q484.MixedSlots
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.ChartPhysical MvPolynomial
open Q484.CrystalFull
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem threeGridZeroRawClearN7 {K L Ω G ι V σ : Type} [Field K] [NumberField K]
    [Field L] [Algebra L K] [Fintype ι] [Fintype V] [Fintype σ] [DecidableEq G]
    {d : ℕ} (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L)
    (c : ι → σ) (P W : σ → Polynomial K) (u : K) (z : G → ι × Fin 3 → K)
    (den : ℕ) (cost : ℝ) :
    let values := fun y (i : ι × Fin 3) => z y (i.1, (![2,0,1] : Fin 3 → Fin 3) i.2)
    let p := fun t a => threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a
    let raw := fun t => productJet J (fun y a =>
      MvPolynomial.map (eval₂Hom (algebraMap L K) (values y)) (p t a))
    let out := fun s y => eval (z y)
      (jetManyTransport c P W (threeGridZeroRawF J r₁ r₂ g₂ q s) u 0)
    (∀ s y, IdealClears (Ideal.span {(den : 𝓞 K)}) (out s y)) →
    jointEnvelope (fun x => ∃ y s, out s y = x) cost →
    (∀ t i j m, IdealClears (Ideal.span {(den : 𝓞 K)}) ((raw t i j).coeff m)) ∧
    jointEnvelope (fun x => ∃ t i j m, (raw t i j).coeff m = x) cost := by
  intro values p raw out clear joint
  have entry (t : Ω) (i j : JetIndex d J × G) (m : V →₀ ℕ) :
      (raw t i j).coeff m = 0 ∨ ∃ y s, out s y = (raw t i j).coeff m := by
    simp only [raw, productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    by_cases hij : i.2 = (1 : Equiv.Perm G) j.2 ∧ j.1.val ≤ i.1.val
    · simp only [hij, ↓reduceIte, coeff_map]
      have small : jetDegree (i.1.val - j.1.val) < J + 1 := by
        apply lt_of_le_of_lt _ (lt_trans i.1.property (Nat.lt_succ_self J))
        unfold jetDegree
        exact Finset.sum_le_sum (fun k _ => Nat.sub_le (i.1.val k) (j.1.val k))
      exact Or.inr ⟨j.2, (t, ⟨i.1.val - j.1.val, small⟩, m),
        threeGridZeroRawEvalN7 J r₁ r₂ g₂ q c P W u (z j.2) (t, ⟨_, small⟩, m)⟩
    · simp only [hij, ↓reduceIte]
      simp
  constructor
  · intro t i j m
    rcases entry t i j m with h | ⟨y,s,h⟩
    · rw [h]
      intro a _
      exact ⟨0, by simp⟩
    · rw [← h]
      exact clear s y
  · apply jointWithZero joint
    rintro _ ⟨t,i,j,m,rfl⟩
    exact entry t i j m

#print axioms threeGridZeroRawClearN7
end Q484.MixedSlots

