import Q484.SignedFull.DirectFinalJetManySumMass
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y Λ : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] {n : ℕ}

section
variable {V : Type} (σ : F →ₐ[ℚ] ℂ) (R : ℕ)
private theorem weightedMassMono (d : V →₀ ℕ) (c : F) :
    nodeMass σ R (monomial d c) ≤ ‖σ c‖ * ∏ i ∈ d.support, (R:ℝ)^d i := by
  unfold nodeMass
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb, Ne.symm hb]
  · intro hd
    rw [notMem_support_iff.mp hd, map_zero, norm_zero, zero_mul]

theorem weightedMassMul (p q : MvPolynomial V F) :
    nodeMass σ R (p*q) ≤ nodeMass σ R p * nodeMass σ R q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  refine (manySum_nodeMass σ R _ _).trans ?_
  conv_rhs => unfold nodeMass; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (manySum_nodeMass σ R _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial]
  refine (weightedMassMono σ R _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul, mul_mul_mul_comm ‖σ (p.coeff d)‖ (∏ i ∈ d.support, (R:ℝ)^d i)]
  congr 1
  change (d+e).prod (fun _ n => (R:ℝ)^n) = d.prod (fun _ n => (R:ℝ)^n) * e.prod (fun _ n => (R:ℝ)^n)
  exact Finsupp.prod_add_index' (by simp) (fun _ a b => pow_add _ a b)

end
theorem finalJetManyWeighted_mass (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : Finset Λ) (f : Λ → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (power : Λ → ℕ) (expo : Λ → J₀ → ℤ) (tor : Y → J₀ → Fˣ)
    (R shift B J d : ℕ) (H M D X₀ : ℝ) (T : Λ → ℝ) (hR : 1 ≤ R + 2*shift)
    (hd : ∀ l ∈ s, (f l).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hp : ∀ l ∈ s, nodeMass σ 1 (f l) ≤ H)
    (hmχ : ∀ i, nodeMass σ 1 (χ i) ≤ M) (hmq : ∀ i, nodeMass σ 1 (q₀ i) ≤ M)
    (hc : ∀ i, ‖σ (c i)‖ ≤ D) (hz : ∀ y i, ‖σ (z y i)‖ ≤ (B:ℝ))
    (hx : ∀ y, ‖σ (scalar y)‖ ≤ X₀) (ht : ∀ l ∈ s, ∀ y, ‖σ (∏ j, (tor y j : F)^expo l j)‖ ≤ T l)
    (factor : Λ → MvPolynomial (FinalParam I J₀ C₀) F) (Z : ℝ)
    (hfac : ∀ l ∈ s, nodeMass σ (R+2*shift) (factor l) ≤ Z)
    (a b : JetIndex n J × Y) :
    let L := R + 2*shift
    let A := (((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+M))) * ((d+J*4:ℕ):ℝ)))^J * H *
        ((max L (max B 1):ℕ):ℝ)^(d+J*4)
    let E := fun l => ((J:ℝ)+1)^n * (1+X₀)^(power l) *
      (T l * max 1 ((∑ j, |(expo l j : ℝ)|)*(2*(1+(n₀:ℝ)+M)))^J) * (L:ℝ)^J
    let P := fun l => productJet J (fun y =>
      jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f l))
        (finalJetExtra e (scalar y) (power l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo l) (tor y)))) a b
    nodeMass σ R (rename signedSlot (finalJetTranslate shift (∑ l ∈ s, factor l * P l))) ≤
      (s.card:ℝ) * (((J:ℝ)+1)^n * A * globalMass s E) * Z := by
  intro L A E P
  have ha : 0 ≤ A := by unfold A; positivity
  rw [map_sum,map_sum]
  refine (manySum_nodeMass σ R _ _).trans ?_
  rw [mul_assoc (s.card:ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [map_mul,map_mul,mul_comm (rename signedSlot (finalJetTranslate shift (factor l)))]
  refine (weightedMassMul σ R _ _).trans (mul_le_mul ?_ ?_ (nodeMass_pos₀ ..)
    (mul_nonneg (by positivity) (globalMass_nonneg s E)))
  swap
  · rw [signedSlot_nodeMass]
    exact (finalJetTranslate_nodeMass σ R shift _).trans (hfac l hl)
  exact (finalJetMany_mass σ curve u₀ n₀ row col χ q₀ label e c z (f l) scalar (power l)
    (expo l) tor R shift B J d H M D X₀ (T l) hR (hd l hl) hχ hq hH hM hD
    (hp l hl) hmχ hmq hc hz hx (ht l hl) a b).trans
    (mul_le_mul_of_nonneg_left (globalMass_le_max E hl) (by positivity))

#print axioms finalJetManyWeighted_mass
end Q484.Signed.Direct

