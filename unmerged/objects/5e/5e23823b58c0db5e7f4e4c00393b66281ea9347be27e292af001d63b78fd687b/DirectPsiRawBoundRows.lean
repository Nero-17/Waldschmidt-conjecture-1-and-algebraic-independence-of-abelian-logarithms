import Q484.SignedFull.DirectPsiRawSampleRows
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
theorem psiRawBoundRows (e : Fin d ≃ Col I (PairIndex I)) (J : ℕ) (p : S → MvPolynomial V F)
    (raw : Rows → V → (Fin d → ℕ) → F) (R : ℝ) (c : ℕ) (Y recvHeight : ℝ)
    (bad : FinitePlace F → Finset Rows) (bad' : InfinitePlace F → Finset Rows)
    (D : Rows → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (r : Rows → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ)
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ u y k, (∑ j,k j) ≤ J → IdealClears (D y) (letterCoeff (p u) (raw y) k))
    (hr : ∀ y v, 0 ≤ r y v) (hs : ∀ v, 0 ≤ s v)
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ n : ℕ,
      D y ≤ v.maximalIdeal.asIdeal ^ n → L ≤ v.maximalIdeal.asIdeal ^ n)
    (bits E : ℕ) (δ K H : ℝ) (A B : Rows → InfinitePlace F → ℝ) (A' B' : InfinitePlace F → ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 1 ≤ K)
    (hpoly : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val → ∀ i k,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (raw y i k)‖ *
        δ^(∑ j, k j) ≤ K)
    (hrate : (2:ℝ)^bits * K^E / δ^J ≤ (2:ℝ)^recvHeight)
    (hA : ∀ y v, 0 ≤ A y v) (hB : ∀ y v, 0 ≤ B y v)
    (hA' : ∀ v, 0 ≤ A' v) (hB' : ∀ v, 0 ≤ B' v)
    (hmass : ∀ (v : InfinitePlace F) u, simplexMass (MvPolynomial.map v.embedding (p u)) ≤ Real.exp H)
    (hall : ∀ (v : InfinitePlace F) y i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A y v + B y v * (∑ t,j t : ℕ)))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A' v + B' v * (∑ t,j t : ℕ)))
    (hrcost : ∀ y v, psiRawArchPrice d E J H (A y v) (B y v) ≤ r y v)
    (hscost : ∀ v, psiRawArchPrice d E J H (A' v) (B' v) ≤ s v)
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

  obtain ⟨full,good⟩ := directPsiRawArchRows p raw bad' H A B A' B' hA hB hA' hB' hdeg hmass hall hgood
  exact psiRawSampleRows q place e J p raw R c Y recvHeight bad bad' D L r s hD hL hclear hr hs
    (fun v u y k hk => (full v u y k hk ()).trans (Real.exp_le_exp.mpr (hrcost y v)))
    (fun v u y hy k hk => (good v u y hy k hk ()).trans (Real.exp_le_exp.mpr (hscost v)))
    hord (directPsiRawRecv q place p raw bad hδ hδ₁ hK hpoly hdeg hrec hrate)
    hR hy hf hcost hprice hsmax hheight hrecv recv q₁ hq hc hj hi hp ht ha hb loci hl ho

#print axioms psiRawBoundRows
end Q484.Signed.Direct
