import Q484.HeightFull.ChosenReciprocalCosts
import Q484.HeightFull.ChosenTorsionPsiRows
namespace Q484.HeightGrid
open Q484.Local Q484.Smooth Q484.Mixed NumberField IsDedekindDomain Q484.Division
open Q484.Crystal Q484.Readout MvPolynomial Q484.Upper Q484.Height Q484.Height.MarkedProjection
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {I₀ S T K Base B₀ : Type} [Fintype S] [Fintype I₀] [LinearOrder I₀]
    [Field K] [NumberField K] [Field Base] [NumberField Base] [AddCommGroup B₀]
    [Fintype (Col I₀ (PairIndex I₀))] [DecidableEq (Col I₀ (PairIndex I₀))]
    {d N : ℕ} [NeZero N]
local notation "ρ" => ChosenGenerator I₀ (PairIndex I₀)
local notation "Υ" => (Fin d → ZMod N)

theorem chosenReciprocalPsiRows (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (n g₂ : K) (X₀ : I₀ → K) :
    ∃ G Z₁ : ℝ, 0 ≤ G ∧ 0 ≤ Z₁ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F]
      (β : killedBy N B₀ ≃+ ZMod N × ZMod N) (coord : B₀ → Fin 3 → F) (root : ZMod N → F),
    let z := fun i => (algebraMap K F (X₀ i))⁻¹
    let x := fun y : Υ => chosenGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap K F n) (algebraMap K F g₂)
    ∀ (terms : S → ℕ → Finset T) (P : S → ℕ → T → MvPolynomial ρ F)
    (index : ∀ u : S, ∀ h, T → Fin h → MarkParam I₀ (PairIndex I₀))
    (cut J D₀ : ℕ)
    (Q : Ideal (𝓞 F)) (hQ : Q ≠ ⊥)
    (H₀ : ℝ)
    (hd : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, (P u n t).totalDegree ≤ D₀)
    (hq : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, IdealClears Q ((P u n t).coeff m))
    (hqA : ∀ (ψ : F →+* ℂ) u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m,
      ‖ψ ((P u n t).coeff m)‖ ≤ Real.exp H₀)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset Υ) (p B : ℕ) (H A recvHeight aMax M : ℝ)
    (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ P, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P r))
    (hM : 0 ≤ M)
    (harch : ∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ r, ‖σ (coord P r)‖ ≤ Real.exp M)
    (s : InfinitePlace F → ℝ),
    let X₂ := Real.log ((12*N^4:ℕ):ℝ)
    let X₁ := X₂ + M
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer (z)) cut
    let a := fun u y k m => (poly u y k).coeff m
    let price := fun (M N : ℝ) => normalizedLogNorm Q + D₀*M +
      J*(G + 2*M) + Real.log (J.factorial:ℝ) + cut*N
    let growth := H₀ + Real.log (((D₀:ℝ)+1)^Fintype.card ρ) +
      J * (G + Real.log ((((Fintype.card ρ:ℝ)+1)*((2:ℝ)+1)^Fintype.card ρ) *
        (((D₀+J*2:ℕ):ℝ)+1)))
    ∀ (hs : ∀ v, 0 ≤ s v)
      (hnum : ∀ v, ∀ u l, l ≤ J → (∑ h ∈ Finset.range (cut+1), ∑ _t ∈ terms u h,
        ((d:ℝ)*d)^l * Real.exp (max 0 growth + M * (D₀+J*2:ℕ) +
          Real.log ((((D₀+J*2:ℕ):ℝ)+1)^Fintype.card ρ)) * (Real.exp Z₁)^h) ≤ Real.exp (s v))
    (hrec : ∀ (v : ↥(receivingPlaces F place)),
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ∃ H₁ M : ℝ, 0 ≤ H₁ ∧ 0 ≤ M ∧
        (∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, ‖σ ((P u n t).coeff m)‖ ≤ Real.exp H₁) ∧
        (‖σ ((12*N^4:ℕ):F)‖⁻¹ ≤ Real.exp M) ∧
        Real.exp (H₁ + D₀*M + J*(G + 2*M + Real.log q)) * (Real.exp Z₁)^cut ≤ (2:ℝ)^recvHeight)
    (hcost : price X₁ Z₁ + coefficientCost ∅ (fun _ => 0) s ≤ H)
    (budget :
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
      0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
      0 ≤ A ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A ∧
      0 ≤ recvHeight ∧ (∀ v, s v / Real.log 2 ≤ aMax) ∧
      (B + ((price X₂ Z₁ + coefficientCost ∅ (fun _ => 0) s) / Real.log 2 + recvHeight) +
        Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
      max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
      (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch), 
    jetRowCosts q place J a R c cost recv arch ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  obtain ⟨G,hG,h⟩ := chosenTorsionPsiRows (N:=N) (S:=S) (T:=T) (B₀:=B₀) e row col q place n g₂
  obtain ⟨Z₁,hZ₁,hZ⟩ := chosenReciprocalCosts q X₀
  refine ⟨G,Z₁,hG,hZ₁,?_⟩
  intro F _ _ _ _ β coord root z x W terms P index cut J D₀ Q hQ H₀ hd hq hqA R c cost recv arch
    sample p B H A recvHeight aMax M hroot hc hM harch s X₂ X₁ poly a price growth
    hs hnum hrec hcost budget
  obtain ⟨hz,hzA,hzR⟩ := hZ F
  have hL := Real.one_le_exp_iff.mpr hZ₁
  refine h F β coord root terms P index z cut J D₀ Q hQ H₀ hd hq hqA R c cost recv arch
    sample p B H A recvHeight aMax Z₁ M (Real.exp Z₁) hroot hc hM hL harch hz
    (fun v => hzA v.embedding) s hs hnum ?_ hcost budget
  intro v
  obtain ⟨H₁,M₁,hH,hM₁,hP,hV,hn⟩ := hrec v
  exact ⟨H₁,M₁,Real.exp Z₁,hH,hM₁,hL,hP,hV,hzR place ((receivingIndex F place).symm v),hn⟩

#print axioms chosenReciprocalPsiRows
end Q484.HeightGrid
