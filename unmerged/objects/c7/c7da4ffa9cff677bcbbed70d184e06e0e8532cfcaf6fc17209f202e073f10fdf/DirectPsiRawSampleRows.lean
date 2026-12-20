import Q484.SignedFull.DirectPsiRawSample
import Q484.SignedFull.DirectPsiRawIdealRows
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
theorem psiRawSampleRows (e : Fin d ≃ Col I (PairIndex I)) (J : ℕ) (p : S → MvPolynomial V F)
    (raw : Rows → V → (Fin d → ℕ) → F) (R : ℝ) (c : ℕ) (Y recvHeight : ℝ)
    (bad : FinitePlace F → Finset Rows) (bad' : InfinitePlace F → Finset Rows)
    (D : Rows → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (r : Rows → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ)
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ u y k, (∑ j,k j) ≤ J → IdealClears (D y) (letterCoeff (p u) (raw y) k))
    (hr : ∀ y v, 0 ≤ r y v) (hs : ∀ v, 0 ≤ s v)
    (hall : ∀ (v : InfinitePlace F) u y k, (∑ j,k j) ≤ J →
      ‖v.embedding (letterCoeff (p u) (raw y) k)‖ ≤ Real.exp (r y v))
    (hgood : ∀ (v : InfinitePlace F) u y, y ∉ bad' v → ∀ k, (∑ j,k j) ≤ J →
      ‖v.embedding (letterCoeff (p u) (raw y) k)‖ ≤ Real.exp (s v))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ n : ℕ,
      D y ≤ v.maximalIdeal.asIdeal ^ n → L ≤ v.maximalIdeal.asIdeal ^ n)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) u y, y ∉ bad v.val →
      ∀ k, (∑ j,k j) ≤ J →
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
        (letterCoeff (p u) (raw y) k)‖ ≤ (2:ℝ)^recvHeight)
    (hR : 2 ≤ R) (hy : R^200 ≤ Y)
    (hf : ballThreshold F / Real.log 2 ≤ Y)
    (hcost : ∀ y, normalizedLogNorm (D y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ Y*Real.log 2)
    (hprice : normalizedLogNorm L + coefficientCost ∅ (fun _ => 0) s ≤ Y*Real.log 2)
    (hsmax : ∀ v, s v ≤ Y*Real.log 2) (hheight : 0 ≤ recvHeight) (hrecv : recvHeight ≤ Y)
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

  have hy1 : 1 ≤ Y := (one_le_pow₀ (by linarith : 1 ≤ R)).trans hy
  have hH : 0 ≤ Y*Real.log 2 := mul_nonneg (zero_le_one.trans hy1) (Real.log_pos (by norm_num)).le
  obtain ⟨sample,_,hsize,_,_,_,hfin,hinf,_⟩ := psiRawSample e R Y (Y*Real.log 2)
    hR hy1 hf hH le_rfl recv c q₁ hq hc hj hi hp ht bad bad' ha hb loci hl ho
  exact psiRawIdealRows q place J p raw R c Y recvHeight sample bad bad' D L r s hD hL
    hclear hr hs hall hgood hord hrec hsize hfin hinf (hc.trans hsize.ge) hR hy hf
    hcost hprice hsmax hheight hrecv

#print axioms psiRawSampleRows
end Q484.Signed.Direct
