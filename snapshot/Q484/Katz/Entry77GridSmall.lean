import Q484.JointCrystal.ManyPairExtend
import Q484.FourierCut.ChartKeepScale
namespace Q484.Katz
open Q484.CrystalFull Q484.Height.ComplexFactor Q484.JointCrystal Q484.Scales Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d : ℕ} (h : Fin d ≃ Letter Unit) (N : ℕ) [NeZero N]

def entry77GridSmall : Finset (Fin (d+1) → ZMod N) :=
  Finset.univ.filter fun x => ∃ i : Option Unit × Fin 2,
    ∀ r, x (logIndex (manyPairIndex h) i r) = 0

theorem entry77GridSmall_keep {x : Fin (d+1) → ZMod N} (hx : x ∉ entry77GridSmall h N)
    (i : Option Unit × Fin 2) : ∃ r, x (logIndex (manyPairIndex h) i r) ≠ 0 := by
  by_contra! hz
  exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hz⟩)

include h in
private theorem entry77Dimension : d = 8 := by
  simpa [Letter,Slots] using Fintype.card_congr h

private theorem entry77SliceCard (i : Option Unit × Fin 2) :
    (Finset.univ.filter fun x : Fin (d+1) → ZMod N =>
      ∀ r, x (logIndex (manyPairIndex h) i r) = 0).card ≤ N^7 := by
  let f := logIndex (manyPairIndex h) i
  have hf : Function.Injective f := by
    intro a b he
    simp only [f, manyPairIndex_log,Fin.succ_inj,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at he
    exact he.2.1
  let T := (Finset.univ : Finset (Fin (d+1))) \ Finset.univ.image f
  have ht : Fintype.card ↥T = 7 := by
    unfold T
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset
      (Finset.subset_univ _),Finset.card_image_of_injective _ hf,
      Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin]
    have := entry77Dimension h
    omega
  let S := Finset.univ.filter fun x : Fin (d+1) → ZMod N => ∀ r, x (f r) = 0
  have hi : Function.Injective (fun x : ↥S => fun t : ↥T => x.val t.val) := by
    intro x y he
    apply Subtype.ext
    funext t
    by_cases hmem : t ∈ Finset.univ.image f
    · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hmem
      exact ((Finset.mem_filter.mp x.property).2 r).trans ((Finset.mem_filter.mp y.property).2 r).symm
    · exact congrFun he ⟨t,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hmem⟩⟩
  have hb := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,ht,ZMod.card,Fintype.card_coe] at hb
  exact hb

theorem entry77GridSmall_card : (entry77GridSmall h N).card ≤ 4*N^7 := by
  let s := fun i : Option Unit × Fin 2 => Finset.univ.filter fun x : Fin (d+1) → ZMod N =>
    ∀ r, x (logIndex (manyPairIndex h) i r) = 0
  have hs : entry77GridSmall h N ⊆ Finset.univ.biUnion s := by
    intro x hx
    obtain ⟨_,i,hi⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_sum (s:=Finset.univ) fun i _ => entry77SliceCard h N i).trans
    (by simp [show Fintype.card (Option Unit × Fin 2) = 4 by decide])

theorem entry77GridSmall_budget {R : ℝ} (hr : 2 ≤ R) (hN : 4 ≤ N)
    (hs : R^62 ≤ (N:ℝ)) {c : ℕ} (hc : (c:ℝ) ≤ R) :
    ((entry77GridSmall h N).card:ℝ)*R^62 + (Fintype.card (Fin (d+1) → ZMod N):ℝ)*c ≤
      (Fintype.card (Fin (d+1) → ZMod N):ℝ)*R^31 := by
  have hdim : Fintype.card (Fin (d+1) → ZMod N) = N^9 := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,entry77Dimension h]
  rw [hdim,Nat.cast_pow]
  have hr1 : 1 ≤ R := by linarith
  have h₁ : ((entry77GridSmall h N).card:ℝ)*R^62 ≤ (N:ℝ)^9 := by
    have ha : ((entry77GridSmall h N).card:ℝ) ≤ (N:ℝ)*N^7 := by
      exact_mod_cast (entry77GridSmall_card h N).trans (Nat.mul_le_mul_right _ hN)
    exact (mul_le_mul ha hs (by positivity) (by positivity)).trans_eq (by ring)
  have h₂ : 1+(c:ℝ) ≤ R^31 := by
    exact le_trans (by nlinarith only [hr,hc] : 1+(c:ℝ) ≤ R^2) (pow_le_pow_right₀ hr1 (by decide))
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (N:ℝ)^9 by positivity)]

theorem entry77GridSmall_scale {m D : ℕ → ℕ} (paper : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ j in atTop, ∀ [NeZero (m j ^ k)] {c : ℕ}, (c:ℝ) ≤ smoothR (m j) →
      ((entry77GridSmall h (m j ^ k)).card:ℝ)*smoothR (m j)^62 +
        (Fintype.card (Fin (d+1) → ZMod (m j ^ k)):ℝ)*c ≤
        (Fintype.card (Fin (d+1) → ZMod (m j ^ k)):ℝ)*smoothR (m j)^31 := by
  filter_upwards [((paper.R_D ((62 : ℕ) : ℝ) zero_lt_one).trans
    (paper.D_m 1 zero_lt_one)).def zero_lt_one,
    paper.m_top.eventually (eventually_ge_atTop 4),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 2)] with j hj hm hr
  intro _ c hc
  have hs : smoothR (m j)^62 ≤ (m j : ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ smoothR (m j)^62), Nat.abs_cast,one_mul] using hj
  exact entry77GridSmall_budget h _ hr (hm.trans (Nat.le_self_pow hk.ne' _))
    (hs.trans (Nat.cast_le.mpr (Nat.le_self_pow hk.ne' _))) hc
#print axioms entry77GridSmall_card
#print axioms entry77GridSmall_scale
end
end Q484.Katz
