import Q484.SignedFull.CommonRegisterFamily
import Q484.TraceFull.AsymDims
import Q484.ExtensionsFull.Dimensions

namespace Q484.Signed
open Q484.General Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Q484.Criterion
open Q484.ExtensionsFull Matrix Real
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

private theorem n4PackCommon {C R H steps d u : ℕ}
    (hc : 0 < C) (hr : 0 < R) (hh : 0 < H) (hd : 0 < d) (hu : 40 ≤ u)
    (hs : (steps:ℝ) + logb 2 d ≤ (u:ℝ)/2)
    (size : logb 2 ((C:ℝ)*R*H) ≤ (steps:ℝ)+logb 2 d+1/(u:ℝ)^201)
    (gap : 7+600*logb 2 u ≤ (steps:ℝ)-logb 2 C-2*logb 2 H) :
    PackedWidths C R H steps d u := by
  let ρ := ⌊(C:ℝ)*R*H*((u:ℝ)^500)⁻¹⌋₊
  have hu' : (40:ℝ) ≤ u := by exact_mod_cast hu
  have one : (1:ℝ) ≤ u := by linarith only [hu']
  have floor : (ρ:ℝ) ≤ (C:ℝ)*R*H*((u:ℝ)^500)⁻¹ :=
    Nat.floor_le (by positivity)
  have rank : (ρ:ℝ)/((C:ℝ)*R*H) ≤ ((u:ℝ)^500)⁻¹ :=
    (div_le_iff₀ (by positivity)).mpr (floor.trans_eq (mul_comm _ _))
  have logpos : 0 < log 2 := log_pos (by norm_num)
  have small : 1/(u:ℝ)^201 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one)
  have full : (C:ℝ)*R*H ≤ (2:ℝ)^u := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    exact ((div_le_iff₀ logpos).mp size).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hs,small,hu']) logpos.le)
  have cap : C*R*H ≤ 2^u := by exact_mod_cast full
  have low : ρ ≤ C*R*H := by
    have bound := floor.trans (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ one)))
    exact_mod_cast bound
  have total : C*R*H + ρ ≤ 2^(2*u) := by
    calc
      _ ≤ 2^u + 2^u := Nat.add_le_add cap (low.trans cap)
      _ = 2^(u+1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) (by omega)
  obtain ⟨r,c,h,hpos,hc₀,hh₀,hcu,hvol,hgap,rep,core,bound⟩ :=
    Q484.TraceFull.node_dimensions (I := Fin R) (H := Fin H) (A := C) (s := steps)
      (ρ := ρ) hc (by simpa only [Fintype.card_fin] using hr) (by simpa only [Fintype.card_fin] using hh) hd (by omega : 2 ≤ u)
      hs (by simpa only [Fintype.card_fin] using size)
      (by simpa only [Fintype.card_fin] using gap)
      (by simpa only [Fintype.card_fin] using rank)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at rep core bound
  exact ⟨r,c,h,hpos,total,hc₀,hh₀,hcu,hvol,hgap,rep,core,bound⟩

theorem n4CommonRegisterWidths {ι : Type*} [Nonempty ι]
    {h m N s H₀ digits width u volume₀ steps d : ℕ} {cap budget tol : ℝ}
    (sample : ι → Matrix (sliceWords m s × sliceEndpoint h m N s) (sliceEndpoint h m N s) ℂ)
    (hu : 40 ≤ u) (hh : 0 < H₀) (hcap : 2 / (2 : ℝ)^digits ≤ cap) (hbudget : 0 ≤ budget)
    (hd : 0 < d) (hs : (steps:ℝ)+logb 2 d ≤ (u:ℝ)/2)
    (hw : width ≤ ⌊(volume₀:ℝ)*H₀*((u:ℝ)^500)⁻¹⌋₊)
    (hreg : ∀ i, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ volume₀ ≤ a*b ∧
      logb 2 ((a:ℝ)*b*H₀) ≤ (steps:ℝ)+logb 2 d+1/(u:ℝ)^205 ∧
      1000*logb 2 u ≤ (steps:ℝ)-logb 2 a-2*logb 2 H₀ ∧ u^1000 ≤ b ∧
      RegisterModel (Fin H₀) (Fin b) h m N s a digits width cap budget tol (sample i)) :
    ∃ C R : ℕ, 0 < C ∧ 0 < R ∧ volume₀ ≤ C*R ∧
      logb 2 ((C:ℝ)*R*H₀) ≤ (steps:ℝ)+logb 2 d+1/(u:ℝ)^201 ∧
      7+600*logb 2 u ≤ (steps:ℝ)-logb 2 C-2*logb 2 H₀ ∧
      PackedWidths C R H₀ steps d u ∧
      let ρ := ⌊(C:ℝ)*R*H₀*((u:ℝ)^500)⁻¹⌋₊
      width ≤ ρ ∧
      (∀ i, RegisterModel (Fin H₀) (Fin R) h m N s C digits width cap budget tol (sample i)) ∧
      (∀ i, RegisterModel (Fin H₀) (Fin R) h m N s C digits ρ cap budget tol (sample i)) := by
  obtain ⟨C,R,hc,hr,lo,size,gap,reg⟩ :=
    commonRegisterFamily (volume₀ := volume₀) (L := (steps:ℝ)+logb 2 d) (S := (steps:ℝ))
      sample hu hh hcap hbudget hreg
  have scale : (volume₀:ℝ) ≤ (C:ℝ)*R := by exact_mod_cast lo
  have legal : width ≤ ⌊(C:ℝ)*R*H₀*((u:ℝ)^500)⁻¹⌋₊ := hw.trans
    (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right scale (by positivity)) (by positivity)))
  refine ⟨C,R,hc,hr,lo,size,gap,n4PackCommon hc hr hh hd hu hs size gap,legal,reg,?_⟩
  intro i
  exact (reg i).cm_pad (Function.Embedding.refl _) (Function.Embedding.refl _)
    (Function.Embedding.refl _) legal hcap hbudget

#print axioms n4CommonRegisterWidths
end Q484.Signed
