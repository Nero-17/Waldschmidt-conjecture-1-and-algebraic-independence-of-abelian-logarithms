import Q484.SignedFull.DirectPsiRawPaidRows
import Q484.SignedFull.DirectPsiRawJetClear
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
open Q484.Readout
theorem psiRawJetRows (e : Fin d ≃ Col I (PairIndex I)) (J : ℕ) (p : S → MvPolynomial V F)
    (raw : Rows → V → (Fin d → ℕ) → F) (R : ℝ) (c : ℕ) (Y M : ℝ)
    (bad : FinitePlace F → Finset Rows) (bad' : InfinitePlace F → Finset Rows)
    (D : Rows → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ y i, JetClears (D y) (D y) 1 J (raw y i))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v →
      emultiplicity v.maximalIdeal.asIdeal (D y) ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (bits E : ℕ) (δ K H : ℝ) (A B : Rows → InfinitePlace F → ℝ) (A' B' : InfinitePlace F → ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 1 ≤ K)
    (hpoly : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val → ∀ i k,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (raw y i k)‖ *
        δ^(∑ j, k j) ≤ K)
    (hk : K ≤ Real.exp M) (hiδ : 1/δ ≤ Real.exp M)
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
    (hbits₀ : (bits:ℝ) ≤ Y/32) (hfac : Real.log (J.factorial:ℝ) ≤ Y/32)
    (hd : ∀ y, ((E:ℝ)+J)*normalizedLogNorm (D y) ≤ Y/16)
    (hl₀ : ((E:ℝ)+J)*normalizedLogNorm L ≤ Y/16)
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
  let Q := Ideal.span {((2:𝓞 F)^bits)}
  refine psiRawPaidRows q place e J p raw R c Y M bad bad'
    (fun y => Q*((D y)^(E+J)*factorialIdeal J)) (Q*(L^(E+J)*factorialIdeal J))
    (fun y => (psiRawJetPrice bits E J (hD y)).1) (psiRawJetPrice bits E J hL).1
    ?_ (fun v hv y hy => psiRawJetOrd v Q (D y) L E J (hord v hv y hy))
    bits E δ K H A B A' B' hδ hδ₁ hK hpoly hdeg hrec (by linarith only [hbits₀,Nat.cast_nonneg (α:=ℝ) bits]) hk hiδ hm
    hA hB hA' hB' hmass hall hgood hH hHY hR hy hf ?_ ?_
    hrange hwide recv q₁ hq hc hj hi hp ht ha hb loci hl ho
  · intro u y k hk'
    rw [pow_add]
    exact psiRawJetClear (p u) (raw y) (hdeg u) (hpoly u) (hclear y) k hk'
  · intro y
    rw [(psiRawJetPrice bits E J (hD y)).2]
    linarith only [hd y,hfac,hbits₀,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) bits)
      (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])]
  · rw [(psiRawJetPrice bits E J hL).2]
    linarith only [hl₀,hfac,hbits₀,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) bits)
      (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])]

#print axioms psiRawJetRows
end Q484.Signed.Direct
