import Q484.SignedFull.PhysicalMassTail
import Q484.Criterion.PairedModel
namespace Q484.HeightGrid
open Q484.Tensor Q484.Quant Q484.Criterion Q484.Smooth Q484.Scales Filter Real
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem physicalLogCard {n u : ℕ} (hn : 0 < n) (hl : logb 2 n ≤ (u:ℝ)) : n ≤ 2^u := by
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at hh
  exact_mod_cast hh

theorem physicalPathBudget {seq D : ℕ → ℕ} (h : PaperScale seq D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
    let u := auxU k (seq i)
    let digits := (seq i)^14
    let entryCap := (2:ℝ)^((seq i)^13)
    let t := u^100
    ∀ {h m₀ N₂ s₀ ρ : ℕ} {K : Type} [Fintype K],
    0 < Fintype.card (sliceData h m₀ N₂ s₀) →
    ((m₀*s₀:ℕ):ℝ) + logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2 →
    Fintype.card K ≤ 2^u →
    Fintype.card (PairedIndex digits (1 + t*(2+2*(m₀*s₀))) K) ≤ 2^u →
    ∀ copies rep : ℕ, 0 < copies → 0 < rep → 0 < h →
      Real.logb 2 ((copies:ℝ)*rep*h) ≤ ((m₀*s₀:ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) + 1/(u:ℝ)^201 →
      (ρ:ℝ)/((copies:ℝ)*rep*h) ≤ ((u:ℝ)^500)⁻¹ →
    let s := m₀*s₀
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
    let Y := sliceEndpoint h m₀ N₂ s₀
    let State := Fin copies × (Fin rep × Fin h)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    seq i ≤ digits * deg ∧
    Fintype.card (PairedIndex digits deg K) ≤ 2^u ∧
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * entryCap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^(seq i)) ≤ (2:ℝ)^(-((u:ℝ)^400)) := by
  filter_upwards [physicalMassTail h hk, ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8)] with i tail hu
  intro u digits entryCap t h m₀ N₂ s₀ ρ K _ hw size hK paired copies rep pc pr ph vol rank s X Y State deg mass
  have hu' : 8 ≤ u := hu
  have huR : 8 ≤ (u:ℝ) := by exact_mod_cast hu'
  let width := Fintype.card (sliceData h m₀ N₂ s₀)
  have hl : 0 ≤ logb 2 width := div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ width from hw) : 1 ≤ (width:ℝ))) (log_pos (by norm_num)).le
  change (s:ℝ)+logb 2 width ≤ (u:ℝ)/2 at size
  change logb 2 ((copies:ℝ)*rep*h) ≤ (s:ℝ) + logb 2 width + 1/(u:ℝ)^201 at vol
  have hs : s ≤ u := by exact_mod_cast (show (s:ℝ) ≤ u by linarith only [size, hl, huR])
  have hwidth : width ≤ 2^u := physicalLogCard (n := width) hw (by linarith only [size,huR,Nat.cast_nonneg (α := ℝ) s])
  have hu1 : 1 ≤ (u:ℝ) := by linarith only [huR]
  have h201 : 1/(u:ℝ)^201 ≤ 1 := by
    rw [div_le_iff₀ (pow_pos (by linarith only [hu1]) _),one_mul]
    exact one_le_pow₀ hu1
  have hstate : copies*rep*h ≤ 2^u := by
    apply physicalLogCard (by positivity)
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith only [size,vol,h201,huR]
  have hr : ρ ≤ copies*rep*h := by
    have hh : (ρ:ℝ)/((copies:ℝ)*rep*h) ≤ 1 := rank.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hu1))
    rw [div_le_iff₀ (by positivity),one_mul] at hh
    exact_mod_cast hh
  have hsum : Fintype.card State + Fintype.card (Fin ρ) ≤ 2^(2*u) := by
    simp only [State,Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc]
    have hp : (2:ℕ)^u+(2:ℕ)^u ≤ 2^(2*u) := by
      rw [← two_mul,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.add_le_add hstate (hr.trans hstate)).trans hp
  obtain ⟨rows,paths,hdeg⟩ := disc_card_tail hu' hs (show t ≤ u^100 from le_rfl) hwidth hsum hK
  have heq : Fintype.card ((Fin t → X) × (Fin t → Y)) = Fintype.card (StationStreams s width t) := by
    simp only [X,Y,sliceEndpoint,sliceWords,StationStreams,s,width,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [← mul_pow,← mul_pow]
    congr 1
    ring
  refine ⟨(Nat.le_self_pow (by decide : 14 ≠ 0) (seq i)).trans (Nat.le_mul_of_pos_right _ (by unfold deg;omega)),paired,?_⟩
  rw [heq]
  exact tail _ mass deg (Real.sqrt_nonneg _) rows (by unfold mass; positivity) paths hdeg

end Q484.HeightGrid
