import Q484.HeightFull.ChosenJetIdealRows
import Q484.HeightFull.MarkedPsiCutIdeal
import Q484.HeightFull.ChosenPsiArchCost

namespace Q484.HeightGrid
open Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

variable {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]


open Q484.Crystal Q484.Readout MvPolynomial

theorem chosenPsiRows {I₀ J₀ T ρ : Type} [Fintype ρ]
    [Fintype J₀] [DecidableEq J₀] [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (e : Fin d ≃ Col I₀ J₀) (row col : J₀ → I₀)
    (W : Col I₀ J₀ → ρ → MvPolynomial ρ F)
    (x : I → ρ → F) (terms : S → ℕ → Finset T) (P : S → ℕ → T → MvPolynomial ρ F)
    (index : ∀ u : S, ∀ h, T → Fin h → MarkParam I₀ J₀)
    (z : I → I₀ → F) (cut J D₀ E₀ : ℕ)
    (Q U : Ideal (𝓞 F)) (X Z : I → Ideal (𝓞 F))
    (H₀ G : ℝ) (hG : 0 ≤ G)
    (hd : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, (P u n t).totalDegree ≤ D₀)
    (he : ∀ i j, (W i j).totalDegree ≤ E₀)
    (hq : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, IdealClears Q ((P u n t).coeff m))
    (hw : ∀ i j m, IdealClears U ((W i j).coeff m))
    (hx : ∀ y j, IdealClears (X y) (x y j)) (hz : ∀ y i, IdealClears (Z y) (z y i))
    (hqA : ∀ (ψ : F →+* ℂ) u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m,
      ‖ψ ((P u n t).coeff m)‖ ≤ Real.exp H₀)
    (hwA : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H : ℝ)
    (A recvHeight aMax : ℝ)
    (L : Ideal (𝓞 F)) (r : I → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ) :
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer (z y)) cut
    let a := fun u y k m => (poly u y k).coeff m
    let D := fun y => Q * X y^D₀ * (U * X y^E₀)^J * factorialIdeal J * Z y^cut
    let growth := H₀ + Real.log (((D₀:ℝ)+1)^Fintype.card ρ) +
      J * (G + Real.log ((((Fintype.card ρ:ℝ)+1)*((E₀:ℝ)+1)^Fintype.card ρ) *
        (((D₀+J*E₀:ℕ):ℝ)+1)))
    let cap := fun (v : InfinitePlace F) y (b : ℝ) => ∃ M N : ℝ, 0 ≤ M ∧ 1 ≤ N ∧
      (∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp M) ∧ (∀ i, ‖v.embedding (z y i)‖ ≤ N) ∧
      ∀ u l, l ≤ J → (∑ h ∈ Finset.range (cut+1), ∑ _t ∈ terms u h,
        ((d:ℝ)*d)^l * Real.exp (max 0 growth + M * (D₀+J*E₀:ℕ) +
          Real.log ((((D₀+J*E₀:ℕ):ℝ)+1)^Fintype.card ρ)) * N^h) ≤ Real.exp b
    ∀ (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
      (hr : ∀ y v, 0 ≤ r y v) (hs : ∀ v, 0 ≤ s v)
      (hall : ∀ v y, cap v y (r y v))
      (hgood : ∀ v y, y ∉ bad' v → cap v y (s v))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ n : ℕ,
      D y ≤ v.maximalIdeal.asIdeal ^ n → L ≤ v.maximalIdeal.asIdeal ^ n)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) u y, y ∉ bad v.val →
      ∀ k, (∑ j,k j) ≤ J → ∀ m,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (a u y k m)‖ ≤
        (2:ℝ)^recvHeight)
    (hcost : ∀ y, normalizedLogNorm (D y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H)
    (budget :
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
      0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
      0 ≤ A ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A ∧
      0 ≤ recvHeight ∧ (∀ v, s v / Real.log 2 ≤ aMax) ∧
      (B + ((normalizedLogNorm L + coefficientCost ∅ (fun _ => 0) s) / Real.log 2 + recvHeight) +
        Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
      max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
      (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch), 
    jetRowCosts q place J a R c cost recv arch ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  intro poly a D growth cap hD hL hr hs hall hgood hord hrec hcost budget
  have archBound (v : InfinitePlace F) (y : I) (b : ℝ) (hb : cap v y b)
      (u : S) (k : Fin d → ℕ) (hk : (∑ i,k i) ≤ J) (m : MarkParam I₀ J₀ →₀ ℕ) :
      ‖v.embedding (a u y k m)‖ ≤ Real.exp b := by
    obtain ⟨M,N,hM,hN,hX,hZ,hnum⟩ := hb
    exact (chosenPsiArchCost e row col W (x y) (terms u) (P u) (index u) (z y) cut k v
      J D₀ E₀ H₀ G M N hk (hd u) he (fun ψ => hqA ψ u) hwA hG hM hX hN hZ m).trans
        (hnum u _ hk)
  refine ⟨chosenJetIdealRows q place J a R c cost recv arch sample p B bad bad' H A recvHeight
    aMax D L r s hD hL ?_ hr hs (fun v u y => archBound v y _ (hall v y) u)
      (fun v u y hy => archBound v y _ (hgood v y hy) u) hord hrec hcost budget, ?_⟩
  · intro u y k hk m
    exact markedPsiCutIdeal e row col W (terms u) (P u) (index u) (x y) k (z y) cut J D₀ E₀
      Q U (X y) (Z y) hk (hd u) he (hq u) hw (hx y) (hz y) m
  · intro u y k hk
    exact chosenPsiDegree e row col W (x y) (terms u) (P u) (index u) (z y) cut k hk

#print axioms chosenPsiRows
end Q484.HeightGrid
