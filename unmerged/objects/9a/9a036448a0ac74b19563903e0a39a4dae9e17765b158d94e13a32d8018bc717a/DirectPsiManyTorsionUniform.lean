import Q484.SignedFull.DirectPsiManyGeneratorUniform
import Q484.HeightFull.ChosenTorsionTriple
namespace Q484.HeightGrid
open Q484.Signed.Direct
open Q484.Local Q484.Smooth Q484.Mixed NumberField IsDedekindDomain Q484.Division
open Q484.Crystal Q484.Readout MvPolynomial Q484.Upper Q484.Height Q484.Height.MarkedProjection
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {I₀ K Base : Type} [Fintype I₀] [LinearOrder I₀]
    [Field K] [NumberField K] [Field Base] [NumberField Base]
    [Fintype (Col I₀ (PairIndex I₀))] [DecidableEq (Col I₀ (PairIndex I₀))]
    {d : ℕ}
local notation "ρ" => ChosenGenerator I₀ (PairIndex I₀)


theorem chosenManyTorsionPsiRows_uniform (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (n : K) (g₂ : PsiAxis I₀ → K) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {N : ℕ} [NeZero N] {B₀ : PsiAxis I₀ → Type} {S T : Type} [∀ i, AddCommGroup (B₀ i)] [Fintype S] (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F]
      (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B₀ i → Fin 3 → F) (root : ZMod N → F),
    let x := fun y : (Fin d → ZMod N) => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenManyGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap K F n) (fun t => algebraMap K F (g₂ t))
    ∀ (terms : S → ℕ → Finset T) (P : S → ℕ → T → MvPolynomial ρ F)
    (index : ∀ u : S, ∀ h, T → Fin h → MarkParam I₀ (PairIndex I₀))
    (z : I₀ → F) (cut J D₀ : ℕ)
    (Q : Ideal (𝓞 F)) (hQ : Q ≠ ⊥)
    (H₀ : ℝ)
    (hd : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, (P u n t).totalDegree ≤ D₀)
    (hq : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, IdealClears Q ((P u n t).coeff m))
    (hqA : ∀ (ψ : F →+* ℂ) u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m,
      ‖ψ ((P u n t).coeff m)‖ ≤ Real.exp H₀)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset (Fin d → ZMod N)) (p B : ℕ) (H A recvHeight aMax Z₁ M L : ℝ)
    (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ i P, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))
    (hM : 0 ≤ M) (hL : 1 ≤ L)
    (harch : ∀ (σ : F →+* ℂ) i P, N • P = 0 → ∀ r, ‖σ (coord i P r)‖ ≤ Real.exp M)
    (hz : jointEnvelope (K:=F) (fun a => ∃ i, z i = a) Z₁)
    (hzA : ∀ (v : InfinitePlace F) i, ‖v.embedding (z i)‖ ≤ L)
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
          Real.log ((((D₀+J*2:ℕ):ℝ)+1)^Fintype.card ρ)) * L^h) ≤ Real.exp (s v))
    (hrec : ∀ (v : ↥(receivingPlaces F place)),
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ∃ H₁ M R₀ : ℝ, 0 ≤ H₁ ∧ 0 ≤ M ∧ 1 ≤ R₀ ∧
        (∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, ‖σ ((P u n t).coeff m)‖ ≤ Real.exp H₁) ∧
        (‖σ ((12*N^4:ℕ):F)‖⁻¹ ≤ Real.exp M) ∧ (∀ i, ‖σ (z i)‖ ≤ R₀) ∧
        Real.exp (H₁ + D₀*M + J*(G + 2*M + Real.log q)) * R₀^cut ≤ (2:ℝ)^recvHeight)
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
  obtain ⟨G,hG,h⟩ := chosenManyGeneratorPsiRows_uniform e row col q place n g₂
  refine ⟨G,hG,?_⟩
  intro N _ B₀ S T _ _ F _ _ _ _ β coord root x W terms P index z cut J D₀ Q hQ H₀ hd hq hqA R c cost recv arch
    sample p B H A recvHeight aMax Z₁ M L hroot hc hM hL harch hz hzA s X₂ X₁ poly a price growth
    hs hnum hrec hcost budget
  have hA := Real.one_le_exp_iff.mpr hM
  obtain ⟨hx,f,hf,hcf,hfx⟩ := chosenManyGeneratorEnvelope e β coord root hroot hc hA harch
  rw [Real.log_exp] at hx
  obtain ⟨g,r,hg,hr,hgz,hza,hcostZ⟩ := hz
  have hcg (t) : coefficientCost t g (fun _ => 0) ≤ Z₁ := by
    refine le_trans ?_ (hcostZ t)
    unfold coefficientCost
    refine add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_)
    exact mul_le_mul_of_nonneg_left (hr v) (by positivity)
  refine h (N:=N) (S:=S) (T:=T) (B₀:=B₀) F β coord root terms P index z cut J D₀ Q hQ H₀ hd hq hqA R c cost recv arch
    sample p B (fun _ => ∅) (fun _ => ∅) H A recvHeight aMax X₁ Z₁ X₂ Z₁ f g hf hg hcf hcg
    (fun y => hx (Multiplicative.ofAdd y)) ⟨g,r,hg,hr,hgz,hza,hcostZ⟩
    (fun v _ y _ => hfx v (Multiplicative.ofAdd y)) (fun v _ i => hgz v _ ⟨i,rfl⟩)
    (fun _ => s) s (fun _ => hs) hs ?_ ?_ ?_ (fun _ => hcost) ?_
  · intro v y
    exact ⟨M,L,hM,hL,chosenManyGeneratorArch e β coord root hroot v.embedding hA
      (harch v.embedding) (Multiplicative.ofAdd y),hzA v,hnum v⟩
  · intro v y _
    exact ⟨M,L,hM,hL,chosenManyGeneratorArch e β coord root hroot v.embedding hA
      (harch v.embedding) (Multiplicative.ofAdd y),hzA v,hnum v⟩
  · intro v y _
    obtain ⟨H₁,M₁,L₁,hH,hM₁,hL₁,hP,hV,hZ,hn⟩ := hrec v
    refine ⟨H₁,M₁,L₁,hH,hM₁,hL₁,hP,?_,hZ,hn⟩
    intro i
    rw [map_natCast] at hV
    exact (chosenManyGeneratorReceive e β coord root hroot hc
      (algebraMap F (receiveField F q place ((receivingIndex F place).symm v)))
      (Multiplicative.ofAdd y) i).trans hV
  · exact ⟨budget.1,budget.2.1,budget.2.2.1,by simp,by simp,budget.2.2.2⟩

#print axioms chosenManyTorsionPsiRows_uniform
end Q484.HeightGrid


