import Q484.SignedFull.DirectPsiRawArchCost
import Q484.SignedFull.DirectPsiRawRecvCost
import Q484.SignedFull.DirectPsiRawNumeric
import Q484.SignedFull.DirectPsiRawBoundRows

import Q484.SignedFull.DirectPsiRawRecv
import Q484.SignedFull.DirectPsiRawArch
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {F I S V : Type} [Fintype S] [Field F] [NumberField F]
    [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Crystal Q484.Height Finset
local notation "Rows" => (Fin d → ZMod N)
private theorem psiRawMeanNonneg (A : InfinitePlace F → ℝ) (ha : ∀ v, 0 ≤ A v) :
    0 ≤ coefficientCost ∅ (fun _ => 0) A := by
  rw [coefficientCost,Finset.sum_empty,zero_add]
  exact Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) (ha v))

theorem psiRawPaidRows (e : Fin d ≃ Col I (PairIndex I)) (J : ℕ) (p : S → MvPolynomial V F)
    (raw : Rows → V → (Fin d → ℕ) → F) (R : ℝ) (c : ℕ) (Y M : ℝ)
    (bad : FinitePlace F → Finset Rows) (bad' : InfinitePlace F → Finset Rows)
    (D : Rows → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ u y k, (∑ j,k j) ≤ J → IdealClears (D y) (letterCoeff (p u) (raw y) k))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ n : ℕ,
      D y ≤ v.maximalIdeal.asIdeal ^ n → L ≤ v.maximalIdeal.asIdeal ^ n)
    (bits E : ℕ) (δ K H : ℝ) (A B : Rows → InfinitePlace F → ℝ) (A' B' : InfinitePlace F → ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 1 ≤ K)
    (hpoly : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val → ∀ i k,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (raw y i k)‖ *
        δ^(∑ j, k j) ≤ K)
    (hbits : (bits:ℝ) ≤ Y/4) (hk : K ≤ Real.exp M) (hiδ : 1/δ ≤ Real.exp M)
    (hm : ((E:ℝ)+J)*M ≤ Y/4)
    (hA : ∀ y v, 0 ≤ A y v) (hB : ∀ y v, 0 ≤ B y v)
    (hA' : ∀ v, 0 ≤ A' v) (hB' : ∀ v, 0 ≤ B' v)
    (hmass : ∀ (v : InfinitePlace F) u, simplexMass (MvPolynomial.map v.embedding (p u)) ≤ Real.exp H)
    (hall : ∀ (v : InfinitePlace F) y i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A y v + B y v * (∑ t,j t : ℕ)))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A' v + B' v * (∑ t,j t : ℕ)))
    (hH : 0 ≤ H) (hHY : H ≤ Y/16)
    (hR : 2 ≤ R) (hy : R^200 ≤ Y)
    (hf : ballThreshold F / Real.log 2 ≤ Y)
    (hd : ∀ y, normalizedLogNorm (D y) ≤ Y/8) (hl₀ : normalizedLogNorm L ≤ Y/8)
    (hrange : ∀ y, ((E:ℝ)+J)*(coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (B y) + ((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (hwide : ∀ v, ((E:ℝ)+J)*(A' v+B' v+((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (recv : Finset (FinitePlace F))
    (q₁ : ℕ) (hq : 0 < q₁) (hc : c ≤ ⌈R^31⌉₊^2) (hj : Fintype.card (I ⊕ (Bool × Fin 2)) ≤ c)
    (hi : 3 * ((⌈R^31⌉₊^2).choose 2 * Fintype.card (I ⊕ (Bool × Fin 2))) < N^2)
    (hp : 3 * (⌈R^31⌉₊^2*⌈R^31⌉₊^2) < Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (ht : 3 * (((recv.card + Fintype.card (InfinitePlace F)) * Fintype.card Rows) * (⌈R^31⌉₊^2).choose c) < q₁^c)
    (ha : ∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (loci : FinitePlace F → Rows → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N))
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) :
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u) (raw y) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  let r := fun y v => psiRawArchPrice d E J H (A y v) (B y v)
  let s := fun v => psiRawArchPrice d E J H (A' v) (B' v)
  have hsum : ((E:ℝ)+J)*(coefficientCost ∅ (fun _ => 0) A' +
      coefficientCost ∅ (fun _ => 0) B' + ((d:ℝ)+1)*Real.log 2) ≤ Y/16 := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun v _ =>
      mul_le_mul_of_nonneg_left (hwide v) (show 0 ≤ (v.mult : ℝ) / Module.finrank ℚ F by positivity))
    simp only [coefficientCost,Finset.sum_empty,zero_add,add_mul,mul_add,Finset.sum_add_distrib,
      ← mul_assoc, ← Finset.sum_mul, infinite_weight_normalized, one_mul] at hh ⊢
    simpa only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hh
  refine psiRawBoundRows q place e J p raw R c Y Y bad bad' D L r s hD hL hclear
    (fun y v => psiRawArchPrice_nonneg d E J hH (hA y v) (hB y v))
    (fun v => psiRawArchPrice_nonneg d E J hH (hA' v) (hB' v)) hord bits E δ K H A B A' B'
    hδ hδ₁ hK hpoly hdeg hrec (directPsiRawRecvCost hδ hK hbits hk hiδ hm) hA hB hA' hB'
    hmass hall hgood (fun _ _ => le_rfl) (fun _ => le_rfl) hR hy hf ?_ ?_
    (fun v => psiRawNumeric_zero d E J H _ _ Y hH hHY (hwide v) (hA' v) (hB' v))
    (by linarith) le_rfl recv q₁ hq hc hj hi hp ht ha hb loci hl ho
  · intro y
    unfold r
    rw [psiRawArchCost]
    exact psiRawNumeric d E J H _ _ Y _ hH hHY (hrange y)
      (psiRawMeanNonneg _ (hA y)) (psiRawMeanNonneg _ (hB y)) (hd y)
  · unfold s
    rw [psiRawArchCost]
    exact psiRawNumeric d E J H _ _ Y _ hH hHY hsum
      (psiRawMeanNonneg _ hA') (psiRawMeanNonneg _ hB') hl₀
#print axioms psiRawPaidRows
end Q484.Signed.Direct
