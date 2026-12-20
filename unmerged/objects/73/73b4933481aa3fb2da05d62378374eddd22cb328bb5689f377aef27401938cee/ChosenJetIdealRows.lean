import Q484.Local.RegisterCost
import Q484.MixedFull.MarkedRowBits
import Q484.MixedFull.JetRowCosts
import Q484.Local.JointFiniteExact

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

theorem chosenJetIdealRows (J : ℕ) {E : Type} (a : S → I → (Fin d → ℕ) → E → F)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H : ℝ)
    (A recvHeight aMax : ℝ)
    (D : I → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (r : I → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ)
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ u y k, (∑ j,k j) ≤ J → ∀ m, IdealClears (D y) (a u y k m))
    (hr : ∀ y v, 0 ≤ r y v) (hs : ∀ v, 0 ≤ s v)
    (hall : ∀ (v : InfinitePlace F) u y k, (∑ j,k j) ≤ J → ∀ m,
      ‖v.embedding (a u y k m)‖ ≤ Real.exp (r y v))
    (hgood : ∀ (v : InfinitePlace F) u y, y ∉ bad' v → ∀ k, (∑ j,k j) ≤ J → ∀ m,
      ‖v.embedding (a u y k m)‖ ≤ Real.exp (s v))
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
      (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch) :
    jetRowCosts q place J a R c cost recv arch := by
  obtain ⟨hn,hp,hR,hb,hb',hH,hB,hA,hA',hv,ha,hlast⟩ := budget
  let entry := fun y z => ∃ u k, (∑ j,k j) ≤ J ∧ ∃ m, a u y k m = z
  have hp₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨f,hf,fin,hfCost⟩ := registerFiniteCost L hL s
  obtain ⟨pos,sum,all⟩ := jointFiniteExact place q (fun w y => y ∉ bad w.val)
    (fun v y => y ∉ bad v) (fun v => f v / Real.log 2) (fun v => s v / Real.log 2)
    recvHeight ((normalizedLogNorm L + coefficientCost ∅ (fun _ => 0) s) / Real.log 2)
    (fun v => div_nonneg (hf v) hp₂.le) hv (fun t => by
      rw [costToBits]; exact div_le_div_of_nonneg_right (hfCost t) hp₂.le) entry
    (by rintro w y hy _ ⟨u,k,hk,m,rfl⟩; exact hrec w u y hy k hk m)
    (by
      rintro v hvr y hy _ ⟨u,k,hk,m,rfl⟩
      rw [← expToBits]
      exact fin v (D y) (hord v hvr y hy) _ (hclear u y k hk m))
  refine ⟨sample,p,B,bad,bad',H,jointRate place q recvHeight (fun v => f v / Real.log 2),
    (fun v => s v / Real.log 2),A,_,recvHeight,aMax,hn,hp,hR,hb,hb',hH,hB,?_,?_,?_,
    hA,hA',pos,(fun v => div_nonneg (hs v) hp₂.le),sum,
    (fun v => (jointRate_receive place q recvHeight _ v).le),ha,hlast⟩
  · intro y
    refine (ideal_joint_envelope (D y) (hD y) (entry y) ?_ (r y) (hr y) ?_).mono
      (fun _ h => h) (hcost y)
    · rintro _ ⟨u,k,hk,m,rfl⟩
      exact hclear u y k hk m
    · rintro v _ ⟨u,k,hk,m,rfl⟩
      exact hall v u y k hk m
  · intro v u y hy k hk m
    exact all v y (by unfold jointGood; split <;> exact hy) _ ⟨u,k,hk,m,rfl⟩
  · intro v u y hy k hk m
    rw [← expToBits]
    exact hgood v u y hy k hk m

#print axioms chosenJetIdealRows
end Q484.HeightGrid
