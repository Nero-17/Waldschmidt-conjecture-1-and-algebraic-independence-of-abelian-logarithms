import Q484.SignedFull.DirectSampledClear
import Q484.SignedFull.DirectSampledDegree
import Q484.HeightFull.ChosenGridCost

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Readout Q484.Tensor MvPolynomial NumberField
open scoped Classical
variable {F X Y I J Ξ V W : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    {m s r : ℕ}

def sampledBase (a dw dc dz dout din : ℕ) : ℕ :=
  Nat.lcm (Nat.lcm (Nat.lcm a dw) dc) (Nat.lcm dz (Nat.lcm dout din))

theorem sampledBase_spec {a dw dc dz dout din : ℕ}
    (ha : 0 < a) (hw : 0 < dw) (hc : 0 < dc) (hz : 0 < dz) (ho : 0 < dout) (hi : 0 < din) :
    let b := sampledBase a dw dc dz dout din
    0 < b ∧ a ∣ b ∧ dw ∣ b ∧ dc ∣ b ∧ dz ∣ b ∧ dout ∣ b ∧ din ∣ b := by
  intro b
  have left : Nat.lcm (Nat.lcm a dw) dc ∣ b := Nat.dvd_lcm_left _ _
  have right : Nat.lcm dz (Nat.lcm dout din) ∣ b := Nat.dvd_lcm_right _ _
  have first := (Nat.dvd_lcm_left _ _).trans left
  have last := (Nat.dvd_lcm_right _ _).trans right
  exact ⟨Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos ha hw) hc) (Nat.lcm_pos hz (Nat.lcm_pos ho hi)),
    (Nat.dvd_lcm_left _ _).trans first, (Nat.dvd_lcm_right _ _).trans first,
    (Nat.dvd_lcm_right _ _).trans left, (Nat.dvd_lcm_left _ _).trans right,
    (Nat.dvd_lcm_left _ _).trans last, (Nat.dvd_lcm_right _ _).trans last⟩

set_option maxHeartbeats 2000000 in
theorem sampled_grid_budget (places : Finset V)
    (letters : ↥places → Ξ → Matrix X X (MvPolynomial (MarkParam I J) F))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    (z : F) (words : W → List (Fin (m*s) × Bool))
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    {a dw dc dz dout din p d n : ℕ}
    (ha : 0 < a) (hw : 0 < dw) (hc : 0 < dc) (hz : 0 < dz) (ho : 0 < dout) (hi : 0 < din)
    (hletters : ∀ v q i j, clearsGrid a (letters v q i j))
    (hweight : ∀ t j, j ∈ S → ∃ k : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F k)
    (hconst : ∀ t i j, ∃ k : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F k)
    (hscalar : ∃ k : 𝓞 F, (dz : F) * z = algebraMap (𝓞 F) F k)
    (hout : ∀ b i j, ∃ k : 𝓞 F, (dout : F) * out b i j = algebraMap (𝓞 F) F k)
    (hin : ∀ i j, ∃ k : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F k)
    (hp : ∀ t z, (digits t z).length ≤ p)
    (hd : ∀ v q i j, (letters v q i j).totalDegree ≤ d)
    (hn : ∀ l, (words l).length ≤ n)
    (grid : ℕ) :
    let base := sampledBase a dw dc dz dout din
    let jet := n*(p*d)
    let degree := 3+(p+1)*n-jet
    let cap := max base (max jet grid)
    let poly := fun v t => (∑ k ∈ S, (C (w t k) : MvPolynomial (MarkParam I J) F) •
      sampledOps (letters v) digits u t k) + (c t).map C
    let P := gridPolynomial places poly z words out input
    0 < base ∧ 1 ≤ cap ∧ base ≤ cap ∧ jet ≤ cap ∧ grid ≤ cap ∧
      (∀ v ∈ places, ∀ i j b, (P v i j b).totalDegree ≤ jet) ∧
      (∀ v ∈ places, ∀ i j b, clearsGrid (base^(degree+jet)*1^(degree+jet)) (P v i j b)) := by
  intro base jet degree cap poly P
  obtain ⟨hpos,da,dw',dc',dz',do',di'⟩ := sampledBase_spec ha hw hc hz ho hi
  have hb : base ≤ cap := le_max_left _ _
  refine ⟨hpos, le_trans hpos hb, hb, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  have deg : ∀ v t i j, (poly v t i j).totalDegree ≤ p*d := fun v =>
    sampled_degree (letters v) (fun t k => digits t (u t k)) w c S (fun t k _ => hp t _) (hd v)
  have hop : ∀ v t i j, clearsGrid (base^(p+1)) (poly v t i j) := by
    intro v
    refine sampled_clear (letters v) digits u w c S (hletters v) hweight hconst hp ?_ ?_
    · rw [pow_succ']
      exact mul_dvd_mul dw' (pow_dvd_pow_of_dvd da p)
    · exact dc'.trans (dvd_pow_self base (Nat.succ_ne_zero p))
  refine gridPolynomial_cost (base := base) (N := 1) (degree := degree) (jetDegree := jet)
    (ec := 1) (eo := 1) (ep := p+1) (ei := 1) places poly z words out input hn deg le_rfl
    hop hout hin hscalar ?_ ?_ ?_ ?_ ?_
  · simpa only [mul_one, pow_one] using dz'
  · simpa only [mul_one, pow_one] using do'
  · simp only [mul_one, dvd_refl]
  · simpa only [mul_one, pow_one] using di'
  · unfold degree
    omega

#print axioms sampled_grid_budget
set_option maxHeartbeats 2000000 in
theorem sampled_grid_budget_tight (places : Finset V)
    (letters : ↥places → Ξ → Matrix X X (MvPolynomial (MarkParam I J) F))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    (z : F) (words : W → List (Fin (m*s) × Bool))
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    {a dw dc dz dout din p d n : ℕ}
    (ha : 0 < a) (hw : 0 < dw) (hc : 0 < dc) (hz : 0 < dz) (ho : 0 < dout) (hi : 0 < din)
    (hletters : ∀ v q i j, clearsGrid a (letters v q i j))
    (hweight : ∀ t j, j ∈ S → ∃ k : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F k)
    (hconst : ∀ t i j, ∃ k : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F k)
    (hscalar : ∃ k : 𝓞 F, (dz : F) * z = algebraMap (𝓞 F) F k)
    (hout : ∀ b i j, ∃ k : 𝓞 F, (dout : F) * out b i j = algebraMap (𝓞 F) F k)
    (hin : ∀ i j, ∃ k : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F k)
    (hp : ∀ t z, (digits t z).length ≤ p)
    (hd : ∀ v q i j, (letters v q i j).totalDegree ≤ d)
    (hn : ∀ l, (words l).length ≤ n)
    (grid : ℕ) :
    let base := sampledBase a dw dc dz dout din
    let jet := n*(p*d)
    let cap := max base (max jet grid)
    let poly := fun v t => (∑ k ∈ S, (C (w t k) : MvPolynomial (MarkParam I J) F) •
      sampledOps (letters v) digits u t k) + (c t).map C
    let P := gridPolynomial places poly z words out input
    0 < base ∧ 1 ≤ cap ∧ base ≤ cap ∧ jet ≤ cap ∧ grid ≤ cap ∧
      (∀ v ∈ places, ∀ i j b, (P v i j b).totalDegree ≤ jet) ∧
      (∀ v ∈ places, ∀ i j b, clearsGrid (base^(3+(p+1)*n)) (P v i j b)) := by
  intro base jet cap poly P
  obtain ⟨hpos,da,dw',dc',dz',do',di'⟩ := sampledBase_spec ha hw hc hz ho hi
  have hb : base ≤ cap := le_max_left _ _
  refine ⟨hpos, le_trans hpos hb, hb, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  have deg : ∀ v t i j, (poly v t i j).totalDegree ≤ p*d := fun v =>
    sampled_degree (letters v) (fun t k => digits t (u t k)) w c S (fun t k _ => hp t _) (hd v)
  have hop : ∀ v t i j, clearsGrid (base^(p+1)) (poly v t i j) := by
    intro v
    refine sampled_clear (letters v) digits u w c S (hletters v) hweight hconst hp ?_ ?_
    · rw [pow_succ']
      exact mul_dvd_mul dw' (pow_dvd_pow_of_dvd da p)
    · exact dc'.trans (dvd_pow_self base (Nat.succ_ne_zero p))
  constructor
  · intro v hv i j b
    let t : ↥places := ⟨v,hv⟩
    change (gridPolynomial places poly z words out input t.val i j b).totalDegree ≤ jet
    rw [gridPolynomial_at]
    exact right_slice_degree (poly t) words out input z (deg t) hn b i j
  · intro v hv i j b
    let t : ↥places := ⟨v,hv⟩
    change clearsGrid _ (gridPolynomial places poly z words out input t.val i j b)
    rw [gridPolynomial_at]
    refine (clearsGrid.slice (hop t) (hout b) hin hscalar hn i j).dvd ?_
    rw [show 3+(p+1)*n = 1+(1+((p+1)*n+1)) by omega]
    exact sliceDenom_dvd (ec := 1) (eo := 1) (ep := p+1) (ei := 1)
      (by simpa only [pow_one] using dz') (by simpa only [pow_one] using do')
      dvd_rfl (by simpa only [pow_one] using di') n

#print axioms sampled_grid_budget_tight
end Q484.Signed.Direct
