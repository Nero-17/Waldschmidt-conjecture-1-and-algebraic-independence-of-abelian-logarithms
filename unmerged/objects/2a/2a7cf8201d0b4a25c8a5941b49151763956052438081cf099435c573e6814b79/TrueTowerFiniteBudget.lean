import Q484.Local.OtherAcceptance
import Q484.Local.ReceivingCost

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.AddChange IsDedekindDomain
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]

theorem trueTowerReceiveExp (v : ↥(primesOverFinset place (𝓞 F))) (z : F) (B : ℝ)
    (hz : ‖algebraMap F (receiveField F p place v) z‖ ≤ Real.exp B) :
    FinitePlace.mk (vPrime (NeZero.ne place) v) z ≤
      Real.exp (receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v))) := by
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  have hc := (receive_scale_le F p place v z (Real.exp B) (Real.exp_pos _).le).mpr hz
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp] at hc
  refine hc.trans_eq (congrArg Real.exp ?_)
  unfold ballWeight receivingCost
  rw [div_right_comm, div_mul_cancel₀ _ hd, mul_comm]

theorem trueTowerFiniteBudget {n N : ℕ} [NeZero N] {ρ : Type} [Fintype ρ]
    {A : AbelianVariety K} {E : VectorExtension A} {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : E.ambientPoints F)
    (label : (Fin n → ZMod N) →+ E.ambientPoints F)
    (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (H : Bool → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ho : ∀ s : Bool, ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ r, coefficientCost r f (fun _ => 0) ≤ H s) ∧
      ∀ v ∉ receivingPlaces F place, ∀ y, ok (s,v) y →
        ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j)) ≤ Real.exp (f v))
    (hr : ∀ (w : ↥(receivingPlaces F place)) (s : Bool) y, ok (s,w.val) y →
      ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j))‖ ≤ Real.exp B) :
    ∃ H₁ : FinitePlace F → ℝ, (∀ v, 0 ≤ H₁ v) ∧
      (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) ∧
      (∀ (v : FinitePlace F) (s : Bool) y, ok (s,v) y →
        ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j)) ≤ Real.exp (H₁ v)) ∧
      (∀ r, coefficientCost r H₁ (fun _ => 0) ≤ H false + H true + Real.log N + B) := by
  choose f hf hc hv using ho
  let g := fun v : FinitePlace F => f false v + f true v + Real.log ((v (N:F))⁻¹)
  have hg (v : FinitePlace F) : 0 ≤ g v :=
    add_nonneg (add_nonneg (hf _ _) (hf _ _)) (integerLog_nonneg _ v)
  refine ⟨fun v => g v + receivingCost p B v, fun v => add_nonneg (hg v)
    (receivingCost_nonneg p hB v), ?_, ?_, ?_⟩
  · intro v
    have hp : 0 < v (N : F) := v.val.pos (Nat.cast_ne_zero.mpr (NeZero.ne N))
    exact (Real.exp_log (inv_pos.mpr hp)).symm.le.trans (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_left (add_nonneg (hf false v) (hf true v))).trans
        (le_add_of_nonneg_right (receivingCost_nonneg p hB v))))
  · intro v s y hy keep j t
    by_cases h : v ∈ receivingPlaces F place
    · let w : ↥(receivingPlaces F place) := ⟨v,h⟩
      have ht := trueTowerReceiveExp p place ((receivingIndex F place).symm w) _ B
        (hr w s y hy keep j t)
      rw [receivingIndex_val] at ht
      exact ht.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hg v)))
    · refine (hv s v h y hy keep j t).trans (Real.exp_le_exp.mpr ?_)
      have hsum : f s v ≤ f false v + f true v := by
        cases s
        · exact le_add_of_nonneg_right (hf true v)
        · exact le_add_of_nonneg_left (hf false v)
      exact (hsum.trans (le_add_of_nonneg_right (integerLog_nonneg N v))).trans
        (le_add_of_nonneg_right (receivingCost_nonneg p hB v))
  · intro r
    refine (receivingCost_add p hB r g (fun _ => 0)).trans (add_le_add ?_ le_rfl)
    have hsum := add_le_add (add_le_add (hc false r) (hc true r)) (integerCost_le N (NeZero.pos N) r)
    simpa only [g,coefficientCost,add_div,Finset.sum_add_distrib,mul_zero,Finset.sum_const_zero,
      add_zero] using hsum

theorem trueTowerFiniteScale {H : Bool → ℝ} {N w : ℕ} {R B : ℝ}
    (hR : 2 ≤ R) (hh : ∀ s, H s ≤ R^w) (hn : Real.log N ≤ R^w) (hb : B ≤ R^w) :
    H false + H true + Real.log N + B ≤ R^(w+2) := by
  rw [pow_add]
  have hp : 0 ≤ R := by linarith
  have hs : (4 : ℝ) ≤ R^2 := by nlinarith
  exact (show H false + H true + Real.log N + B ≤ R^w * 4 by
    linarith [hh false,hh true]).trans (mul_le_mul_of_nonneg_left hs (pow_nonneg hp _))

#print axioms trueTowerFiniteBudget
#print axioms trueTowerFiniteScale
end Q484.Mixed
