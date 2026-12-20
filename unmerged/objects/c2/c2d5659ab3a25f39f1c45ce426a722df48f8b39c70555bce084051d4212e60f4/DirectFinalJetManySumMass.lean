import Q484.SignedFull.DirectFinalJetManyMass
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y Λ : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] {n : ℕ}

theorem manySum_nodeMass {V : Type} (σ : F →ₐ[ℚ] ℂ) (R : ℕ) {α : Type} (s : Finset α) (p : α → MvPolynomial V F) :
    nodeMass σ R (∑ i ∈ s, p i) ≤ ∑ i ∈ s, nodeMass σ R (p i) := by
  let w := fun d : V →₀ ℕ => ∏ i ∈ d.support, (R:ℝ)^d i
  have hw (d) : 0 ≤ w d := Finset.prod_nonneg fun _ _ => by positivity
  let t := (∑ i ∈ s, p i).support
  unfold nodeMass
  refine le_trans (b := ∑ d ∈ t, ∑ i ∈ s, ‖σ ((p i).coeff d)‖ * w d) ?_ ?_
  · refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_sum, map_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw d)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (show t ⊆ t ∪ (p i).support from Finset.subset_union_left)
    (f := fun d => ‖σ ((p i).coeff d)‖ * w d)
    (fun d _ _ => mul_nonneg (norm_nonneg _) (hw d))).trans (le_of_eq ?_)
  symm
  exact Finset.sum_subset Finset.subset_union_right fun d _ hd =>
    by rw [notMem_support_iff.mp hd, map_zero, norm_zero, zero_mul]


theorem finalJetManySum_mass (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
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
    nodeMass σ R (rename signedSlot (finalJetTranslate shift (∑ l ∈ s, P l))) ≤
      (s.card:ℝ) * (((J:ℝ)+1)^n * A * globalMass s E) := by
  intro L A E P
  have ha : 0 ≤ A := by unfold A; positivity
  rw [map_sum,map_sum]
  refine (manySum_nodeMass σ R _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l hl => ?_
  exact (finalJetMany_mass σ curve u₀ n₀ row col χ q₀ label e c z (f l) scalar (power l)
    (expo l) tor R shift B J d H M D X₀ (T l) hR (hd l hl) hχ hq hH hM hD
    (hp l hl) hmχ hmq hc hz hx (ht l hl) a b).trans
    (mul_le_mul_of_nonneg_left (globalMass_le_max E hl) (by positivity))

#print axioms finalJetManySum_mass
end Q484.Signed.Direct
