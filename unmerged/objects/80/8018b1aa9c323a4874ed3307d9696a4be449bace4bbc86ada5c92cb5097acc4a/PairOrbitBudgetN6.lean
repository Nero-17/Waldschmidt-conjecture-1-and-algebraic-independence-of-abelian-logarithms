import Q484.Scales.CoordinateGrid

namespace Q484.JointCrystal
open Q484.Scales Q484.Smooth Filter
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem pairOrbitBudgetN6 {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
    let U := auxU k (seq i)
    let R := smoothR (seq i)
    let x := gridY (seq i)
    ∀ {Y A I : Type} [Fintype Y] [Fintype A] [Fintype I] (a r r₁ err fee : ℕ),
    let size := Fintype.card ((Y × Fin a) × Fin r)
    let gap := size - Fintype.card ((Y × A) × I)
    let charge := k * (3 * 2^k) * (err + (fee + gap))
    size ≤ 2^(U^2) → r₁ ≤ size/(2*U^500) →
    (err:ℝ)*R^3 ≤ size → (fee:ℝ)*R^3 ≤ size → (gap:ℝ)*R^3 ≤ size →
    charge ≤ 2^(U^2) ∧ ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
      (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹ := by
  filter_upwards [paper.coordinate_grid hk (b:=1) (by decide)] with i grid
  intro U R x Y A I _ _ _ a r r₁ err fee size gap charge hsize hr he hf hg
  obtain ⟨hu,_,_,_,_,_,_,_,_,_,cost⟩ := grid
  obtain ⟨be,bf⟩ := cost size err fee he hf
  have bg := (cost size err gap he hg).2
  let n := k*(3*2^k)
  let w := (waveIndices x).card
  have estimate (v c : ℕ) (h : w*n*v ≤ size/(c*U^500)) :
      w*n*v ≤ size/U^500/c := by rw [Nat.div_div_eq_div_mul, mul_comm (U^500)]; exact h
  have e := estimate err 4 be
  have f := estimate fee 8 bf
  have g := estimate gap 8 bg
  have hhalf : r₁ ≤ size/U^500/2 := by rw [Nat.div_div_eq_div_mul, mul_comm (U^500)]; exact hr
  have total : r₁ + w*charge ≤ size/U^500 := by
    change r₁ + w*(n*(err+(fee+gap))) ≤ _
    rw [← mul_assoc, mul_add, mul_add]
    omega
  have hw : 0 < w := by simp [w, waveIndices]
  constructor
  · exact (Nat.le_mul_of_pos_left charge hw).trans
      ((Nat.le_add_left _ _).trans (total.trans ((Nat.div_le_self _ _).trans hsize)))
  · have up : 0 < U := lt_of_lt_of_le (by decide : 0 < 1024) hu
    have h := (Nat.le_div_iff_mul_le (by positivity : 0 < U^500)).mp total
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (U:ℝ)^500)]
    have h' : (r₁ + w*charge : ℕ) * U^500 ≤ a*r*Fintype.card Y := by
      unfold size at h
      simp only [Fintype.card_prod, Fintype.card_fin] at h
      exact h.trans_eq (by ac_rfl)
    simp only [Fintype.card_fin]
    exact_mod_cast h'

#print axioms pairOrbitBudgetN6
end Q484.JointCrystal
