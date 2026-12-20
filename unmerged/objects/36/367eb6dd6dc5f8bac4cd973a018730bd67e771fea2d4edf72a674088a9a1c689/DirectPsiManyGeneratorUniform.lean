import Q484.SignedFull.DirectPsiManyGeneratorCosts
import Q484.SignedFull.DirectPsiManyGeneratorPoint
import Q484.HeightFull.ChosenPsiCoordinateRows
import Q484.HeightFull.ChosenGeneratorCosts
import Q484.HeightFull.ChosenGeneratorPoint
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


theorem chosenManyGeneratorPsiRows_uniform (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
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
    (sample : Finset (Fin d → ZMod N)) (p B : ℕ) (bad : FinitePlace F → Finset (Fin d → ZMod N))
    (bad' : InfinitePlace F → Finset (Fin d → ZMod N)) (H : ℝ)
    (A recvHeight aMax : ℝ)
    (X₁ Z₁ X₂ Z₂ : ℝ)
    (f g : FinitePlace F → ℝ)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v)
    (hcf : ∀ t, coefficientCost t f (fun _ => 0) ≤ X₂)
    (hcg : ∀ t, coefficientCost t g (fun _ => 0) ≤ Z₂)
    (hx : ∀ y, jointEnvelope (K:=F) (fun z => ∃ i, x y i = z) X₁)
    (hz : jointEnvelope (K:=F) (fun a => ∃ i, z i = a) Z₁)
    (hfx : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ i, v (x y i) ≤ Real.exp (f v))
    (hgz : ∀ v ∉ receivingPlaces F place, ∀ i, v (z i) ≤ Real.exp (g v))
    (r : (Fin d → ZMod N) → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ),
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer (z)) cut
    let a := fun u y k m => (poly u y k).coeff m
    let price := fun (M N : ℝ) => normalizedLogNorm Q + D₀*M +
      J*(G + 2*M) + Real.log (J.factorial:ℝ) + cut*N
    let growth := H₀ + Real.log (((D₀:ℝ)+1)^Fintype.card ρ) +
      J * (G + Real.log ((((Fintype.card ρ:ℝ)+1)*((2:ℝ)+1)^Fintype.card ρ) *
        (((D₀+J*2:ℕ):ℝ)+1)))
    let cap := fun (v : InfinitePlace F) y (b : ℝ) => ∃ M N : ℝ, 0 ≤ M ∧ 1 ≤ N ∧
      (∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp M) ∧ (∀ i, ‖v.embedding (z i)‖ ≤ N) ∧
      ∀ u l, l ≤ J → (∑ h ∈ Finset.range (cut+1), ∑ _t ∈ terms u h,
        ((d:ℝ)*d)^l * Real.exp (max 0 growth + M * (D₀+J*2:ℕ) +
          Real.log ((((D₀+J*2:ℕ):ℝ)+1)^Fintype.card ρ)) * N^h) ≤ Real.exp b
    ∀       (hr : ∀ y v, 0 ≤ r y v) (hs : ∀ v, 0 ≤ s v)
      (hall : ∀ v y, cap v y (r y v))
      (hgood : ∀ v y, y ∉ bad' v → cap v y (s v))
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ∃ H₁ M N : ℝ, 0 ≤ H₁ ∧ 0 ≤ M ∧ 1 ≤ N ∧
        (∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, ‖σ ((P u n t).coeff m)‖ ≤ Real.exp H₁) ∧
        (∀ i, ‖σ (x y i)‖ ≤ Real.exp M) ∧ (∀ i, ‖σ (z i)‖ ≤ N) ∧
        Real.exp (H₁ + D₀*M + J*(G + 2*M + Real.log q)) * N^cut ≤ (2:ℝ)^recvHeight)
    (hcost : ∀ y, price X₁ Z₁ + coefficientCost ∅ (fun _ => 0) (r y) ≤ H)
    (budget :
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
      (∀ l (x : Fin d → ZMod N), (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      (∀ l (x : Fin d → ZMod N), (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
      0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
      0 ≤ A ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A ∧
      0 ≤ recvHeight ∧ (∀ v, s v / Real.log 2 ≤ aMax) ∧
      (B + ((price X₂ Z₂ + coefficientCost ∅ (fun _ => 0) s) / Real.log 2 + recvHeight) +
        Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
      max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
      (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch), 
    jetRowCosts q place J a R c cost recv arch ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  obtain ⟨G,hG,hallW⟩ := chosenManyGeneratorCosts e q n g₂
  refine ⟨G,hG,?_⟩
  intro N _ B₀ S T _ _ F _ _ _ _ β coord root x W terms P index z cut J D₀ Q hQ H₀ hd hq hqA R c cost recv arch
    sample p B bad bad' H A recvHeight aMax X₁ Z₁ X₂ Z₂ f g hf hg hcf hcg hx hz hfx hgz r s
    poly a price growth cap hr hs hall hgood hrec hcost budget
  obtain ⟨he,⟨U,hU,nU,hw⟩,hwA,hwR⟩ := hallW F
  have hprice (M L : ℝ) : normalizedLogNorm Q + D₀*M +
      J*(normalizedLogNorm U + 2*M) + Real.log (J.factorial:ℝ) + cut*L ≤ price M L := by
    unfold price
    gcongr
  refine chosenPsiCoordinateRows q place e row col W x terms P index (fun _ => z) cut J D₀ 2
    Q U hQ hU H₀ G hG hd he hq hw hqA hwA R c cost recv arch sample p B bad bad' H A
    recvHeight aMax X₁ Z₁ X₂ Z₂ f g hf hg hcf hcg hx (fun _ => hz) hfx
    (fun v hv _ _ => hgz v hv) r s hr hs ?_ ?_ ?_ ?_ ?_
  · simpa only [Nat.cast_ofNat] using hall
  · simpa only [Nat.cast_ofNat] using hgood
  · intro v y hy
    obtain ⟨H₁,M,L,hH,hM,hL,hP,hX,hZ,hn⟩ := hrec v y hy
    let V := receiveField F q place ((receivingIndex F place).symm v)
    obtain ⟨a₀,ha₀⟩ := NormedField.exists_one_lt_norm ℚ_[q]
    letI : NontriviallyNormedField V :=
      { (inferInstance : NormedField V) with non_trivial := ⟨algebraMap ℚ_[q] V a₀, by
          rw [norm_algebraMap' V a₀]; exact ha₀⟩ }
    refine ⟨H₁,G,M,L,hH,hG,hM,hL,hP,hwR (Cp:=receiveField F q place ((receivingIndex F place).symm v)) (algebraMap F
      (receiveField F q place ((receivingIndex F place).symm v))),hX,hZ,?_⟩
    simpa only [Nat.cast_ofNat] using hn
  · intro y
    exact (add_le_add (by simpa only [Nat.cast_ofNat] using hprice X₁ Z₁) le_rfl).trans (hcost y)
  · obtain ⟨hn,hp,hR,hb,hb',hH,hB,hA,hA',hv,ha,hc,rest⟩ := budget
    refine ⟨hn,hp,hR,hb,hb',hH,hB,hA,hA',hv,ha,le_trans ?_ hc,rest⟩
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add (add_le_add le_rfl
      (add_le_add (div_le_div_of_nonneg_right (add_le_add (hprice X₂ Z₂) le_rfl) hlog.le) le_rfl))
      le_rfl) le_rfl) hlog.le

#print axioms chosenManyGeneratorPsiRows_uniform
end Q484.HeightGrid
