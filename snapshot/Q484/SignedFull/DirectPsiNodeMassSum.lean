import Q484.HeightFull.ChosenPsiJet
import Q484.SignedFull.DirectFinalJetManyWeightedMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Readout MvPolynomial
open scoped Classical
variable {I J T A F V : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ) (L : ℕ)

private theorem psiNodeMono (d : V →₀ ℕ) (c : F) :
    nodeMass σ L (monomial d c) ≤ ‖σ c‖ * ∏ i ∈ d.support, (L:ℝ)^d i := by
  unfold nodeMass
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [coeff_monomial,hb,Ne.symm hb]
  · intro hd
    rw [notMem_support_iff.mp hd,map_zero,norm_zero,zero_mul]

private theorem psiNodeC (c : F) : nodeMass σ L (C c : MvPolynomial V F) ≤ ‖σ c‖ := by
  simpa using psiNodeMono σ L (0 : V →₀ ℕ) c

private theorem psiNodeProd (s : Finset A) (p : A → MvPolynomial V F) {B : ℝ}
    (h : ∀ i, nodeMass σ L (p i) ≤ B) :
    nodeMass σ L (∏ i ∈ s, p i) ≤ B^s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using psiNodeC (V:=V) σ L 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact (weightedMassMul σ L _ _).trans (mul_le_mul (h i) ih (nodeMass_pos₀ ..)
      ((nodeMass_pos₀ ..).trans (h i)))

theorem chosenPsiCut_nodeMass (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (small : I → F) (cut : ℕ)
    {B M : ℝ} (_hb : 1 ≤ B) (hL : (L:ℝ) ≤ B)
    (hs : ∀ i, ‖σ (small i)‖ ≤ B)
    (hq : ∀ h ≤ cut, ∀ t ∈ terms h, ∀ m, ‖σ ((q h t).coeff m)‖ ≤ M)
    (hm : 0 ≤ M) (m : A →₀ ℕ) :
    nodeMass σ L ((chosenPsiCut terms q index small cut).coeff m) ≤
      ∑ h ∈ Finset.range (cut+1), ∑ _t ∈ terms h, M*B^h := by
  have hx (i : MarkParam I J) : nodeMass σ L (smallCoordinate small i) ≤ B := by
    cases i with
    | inl j =>
      refine le_trans ?_ hL
      have hw := psiNodeMono σ L (Finsupp.single (Sum.inl j : MarkParam I J) 1) 1
      simp at hw
      exact hw
    | inr i => exact (psiNodeC σ L _).trans (hs i)
  simp only [chosenPsiCut,coeff_sum,coeff_C_mul,coeff_map]
  refine (manySum_nodeMass σ L _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  refine (manySum_nodeMass σ L _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [mul_comm]
  refine (weightedMassMul σ L _ _).trans (mul_le_mul
    ((psiNodeC σ L _).trans (hq h (Nat.le_of_lt_succ (Finset.mem_range.mp hh)) t ht m))
    ?_ (nodeMass_pos₀ ..) hm)
  simpa using psiNodeProd σ L Finset.univ (fun j => smallCoordinate small (index h t j))
    (fun j => hx (index h t j))

#print axioms chosenPsiCut_nodeMass
end Q484.Signed.Direct
