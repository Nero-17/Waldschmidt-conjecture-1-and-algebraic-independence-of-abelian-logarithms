import Q484.HeightFull.ChosenPsiReceiveRows
import Q484.HeightFull.ChosenPsiNorm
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

theorem chosenPsiCoordinateRows {I₀ J₀ T ρ : Type} [Fintype ρ]
    [Fintype J₀] [DecidableEq J₀] [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (e : Fin d ≃ Col I₀ J₀) (row col : J₀ → I₀)
    (W : Col I₀ J₀ → ρ → MvPolynomial ρ F)
    (x : I → ρ → F) (terms : S → ℕ → Finset T) (P : S → ℕ → T → MvPolynomial ρ F)
    (index : ∀ u : S, ∀ h, T → Fin h → MarkParam I₀ J₀)
    (z : I → I₀ → F) (cut J D₀ E₀ : ℕ)
    (Q U : Ideal (𝓞 F)) (hQ : Q ≠ ⊥) (hU : U ≠ ⊥)
    (H₀ G : ℝ) (hG : 0 ≤ G)
    (hd : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, (P u n t).totalDegree ≤ D₀)
    (he : ∀ i j, (W i j).totalDegree ≤ E₀)
    (hq : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, IdealClears Q ((P u n t).coeff m))
    (hw : ∀ i j m, IdealClears U ((W i j).coeff m))
    (hqA : ∀ (ψ : F →+* ℂ) u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m,
      ‖ψ ((P u n t).coeff m)‖ ≤ Real.exp H₀)
    (hwA : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H : ℝ)
    (A recvHeight aMax : ℝ)
    (X₁ Z₁ X₂ Z₂ : ℝ)
    (f g : FinitePlace F → ℝ)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v)
    (hcf : ∀ t, coefficientCost t f (fun _ => 0) ≤ X₂)
    (hcg : ∀ t, coefficientCost t g (fun _ => 0) ≤ Z₂)
    (hx : ∀ y, jointEnvelope (K:=F) (fun z => ∃ i, x y i = z) X₁)
    (hz : ∀ y, jointEnvelope (K:=F) (fun a => ∃ i, z y i = a) Z₁)
    (hfx : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ i, v (x y i) ≤ Real.exp (f v))
    (hgz : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ i, v (z y i) ≤ Real.exp (g v))
    (r : I → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ) :
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer (z y)) cut
    let a := fun u y k m => (poly u y k).coeff m
    let price := fun (M N : ℝ) => normalizedLogNorm Q + D₀*M +
      J*(normalizedLogNorm U + E₀*M) + Real.log (J.factorial:ℝ) + cut*N
    let growth := H₀ + Real.log (((D₀:ℝ)+1)^Fintype.card ρ) +
      J * (G + Real.log ((((Fintype.card ρ:ℝ)+1)*((E₀:ℝ)+1)^Fintype.card ρ) *
        (((D₀+J*E₀:ℕ):ℝ)+1)))
    let cap := fun (v : InfinitePlace F) y (b : ℝ) => ∃ M N : ℝ, 0 ≤ M ∧ 1 ≤ N ∧
      (∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp M) ∧ (∀ i, ‖v.embedding (z y i)‖ ≤ N) ∧
      ∀ u l, l ≤ J → (∑ h ∈ Finset.range (cut+1), ∑ _t ∈ terms u h,
        ((d:ℝ)*d)^l * Real.exp (max 0 growth + M * (D₀+J*E₀:ℕ) +
          Real.log ((((D₀+J*E₀:ℕ):ℝ)+1)^Fintype.card ρ)) * N^h) ≤ Real.exp b
    ∀       (hr : ∀ y v, 0 ≤ r y v) (hs : ∀ v, 0 ≤ s v)
      (hall : ∀ v y, cap v y (r y v))
      (hgood : ∀ v y, y ∉ bad' v → cap v y (s v))
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ∃ H₁ G₁ M N : ℝ, 0 ≤ H₁ ∧ 0 ≤ G₁ ∧ 0 ≤ M ∧ 1 ≤ N ∧
        (∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, ‖σ ((P u n t).coeff m)‖ ≤ Real.exp H₁) ∧
        (∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G₁) ∧
        (∀ i, ‖σ (x y i)‖ ≤ Real.exp M) ∧ (∀ i, ‖σ (z y i)‖ ≤ N) ∧
        Real.exp (H₁ + D₀*M + J*(G₁ + E₀*M + Real.log q)) * N^cut ≤ (2:ℝ)^recvHeight)
    (hcost : ∀ y, price X₁ Z₁ + coefficientCost ∅ (fun _ => 0) (r y) ≤ H)
    (budget :
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
      0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
      0 ≤ A ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A ∧
      0 ≤ recvHeight ∧ (∀ v, s v / Real.log 2 ≤ aMax) ∧
      (B + ((price X₂ Z₂ + coefficientCost ∅ (fun _ => 0) s) / Real.log 2 + recvHeight) +
        Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
      max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
      (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch), 
    jetRowCosts q place J a R c cost recv arch ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  intro poly a price growth cap hr hs hall hgood hrec hcost budget
  let good := fun (v : FinitePlace F) y => v ∉ receivingPlaces F place ∧ y ∉ bad v
  obtain ⟨X,X₀,hX,hX₀,nX,nX₀,cX,oX⟩ := chosenLocalIdeals _ good X₁ X₂ f hf hcf hx
    (by rintro v y ⟨hv,hy⟩ _ ⟨i,rfl⟩; exact hfx v hv y hy i)
  obtain ⟨Z,Z₀,hZ,hZ₀,nZ,nZ₀,cZ,oZ⟩ := chosenLocalIdeals _ good Z₁ Z₂ g hg hcg hz
    (by rintro v y ⟨hv,hy⟩ _ ⟨i,rfl⟩; exact hgz v hv y hy i)
  have each (y : I) := chosenPsiNorm D₀ E₀ J cut hQ hU (hX y) (hZ y) (nX y) (nZ y)
  obtain ⟨hL,hnL⟩ := chosenPsiNorm D₀ E₀ J cut hQ hU hX₀ hZ₀ nX₀ nZ₀
  refine chosenPsiReceiveRows q place e row col W x terms P index z cut J D₀ E₀ Q U X Z H₀ G hG
    hd he hq hw (fun y i => cX y _ ⟨i,rfl⟩) (fun y i => cZ y _ ⟨i,rfl⟩)
    hqA hwA R c cost recv arch sample p B bad bad' H A recvHeight aMax _ r s
    (fun y => (each y).1) hL hr hs hall hgood ?_ hrec ?_ ?_
  · intro v hv y hy
    exact chosenPsiOrder v Q U (X y) (Z y) X₀ Z₀ D₀ E₀ J cut
      (oX v y ⟨hv,hy⟩) (oZ v y ⟨hv,hy⟩)
  · intro y
    exact (add_le_add (each y).2 le_rfl).trans (hcost y)
  · obtain ⟨hn,hp,hR,hb,hb',hH,hB,hA,hA',hv,ha,hc,rest⟩ := budget
    refine ⟨hn,hp,hR,hb,hb',hH,hB,hA,hA',hv,ha,le_trans ?_ hc,rest⟩
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add (add_le_add le_rfl
      (add_le_add (div_le_div_of_nonneg_right (add_le_add hnL le_rfl) hlog.le) le_rfl))
      le_rfl) le_rfl) hlog.le

#print axioms chosenPsiCoordinateRows
end Q484.HeightGrid
