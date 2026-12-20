import Q484.Unnumbered.RectSubgroup
import Q484.Tensor.Separation
import Q484.Stopping.LatticeSampling
namespace Q484.Tensor
open Q484.Stopping
local notation "Idx" => Fin 3 × Fin 3
variable {N m : ℕ} [NeZero N] [NeZero m]
set_option maxHeartbeats 800000
theorem rect_sep (hm : m ∣ N) (H : ℤ) (τ b : ℂ)
    (f g : Multiplicative (Idx → ZMod N))
    (eq : latticePair (rectSubgroup hm H) f = latticePair (rectSubgroup hm H) g)
    (ne : g ≠ f) :
    ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| ≤
      ‖latticeNode (fun i : Idx => sepZ τ b i.1 i.2) f -
       latticeNode (fun i : Idx => sepZ τ b i.1 i.2) g‖ := by
  let d := latticeLift f - latticeLift g
  have h := (latticePair_eq_iff (rectSubgroup hm H) f g d
    (by intro i; simp only [d,Pi.sub_apply,Int.cast_sub,latticeLift_cast])).mp eq
  have test (i : Idx) (a : ℤ) (ha : (a : ZMod m) = 0 ∨ (i ≠ (1,1) ∧ i ≠ (1,2))) :
      (N:ℤ) ∣ d i * a := by
    have ht := h (fun j => if j = i then a else 0) (by
      rw [rectSubgroup_mem]
      rcases ha with ha|⟨h₁,h₂⟩
      · split_ifs <;> simp only [Int.cast_zero,map_sub,map_mul,map_intCast,map_zero,ha,mul_zero,sub_zero]
      · simp [Ne.symm h₁,Ne.symm h₂])
    simpa [mul_ite] using ht
  have off (i : Idx) (h₁ : i ≠ (1,1)) (h₂ : i ≠ (1,2)) : d i = 0 := by
    have hh : (N:ℤ) ∣ d i := by simpa using test i 1 (.inr ⟨h₁,h₂⟩)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by
      have hl : |d i| < (N:ℤ) := latticeLift_diff_lt f g i
      rw [← Int.natCast_natAbs] at hl
      exact_mod_cast hl)
  have dv (i : Idx) : ((N/m : ℕ):ℤ) ∣ d i := by
    obtain ⟨t,ht⟩ := test i m (.inl (by simp))
    refine ⟨t,mul_right_cancel₀ (show (m:ℤ) ≠ 0 by exact_mod_cast NeZero.ne m) ?_⟩
    rw [ht,mul_right_comm,← Nat.cast_mul,Nat.div_mul_cancel hm]
  obtain ⟨p,hp⟩ := dv (1,1)
  obtain ⟨q,hq⟩ := dv (1,2)
  have nz : p ≠ 0 ∨ -q ≠ 0 := by
    by_contra! he
    apply ne
    symm
    apply latticeLift_injective
    apply sub_eq_zero.mp
    change d = 0
    funext i
    by_cases hi : i = (1,1)
    · simp [hi,hp,he.1]
    by_cases hj : i = (1,2)
    · simp [hj,hq,neg_eq_zero.mp he.2]
    exact off i hi hj
  rw [latticeNode_sub,integralForm_apply]
  have sum : (∑ i : Idx, (d i : ℂ) * sepZ τ b i.1 i.2) =
      (((N/m:ℕ):ℝ):ℂ)*b*((p:ℂ)*b+(-q:ℤ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({(1,1),(1,2)} : Finset Idx)) (by
      intro i _ hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [off i hi.1 hi.2])]
    generalize N / m = r at hp hq ⊢
    simp [hp,hq,sepZ]
    <;> ring
  rw [sum]
  exact separation_lower_bound _ (by positivity) b p (-q) nz
#print axioms rect_sep


theorem rect_sampling (hm : m ∣ N) (H : ℤ) [Fintype (rectSubgroup hm H)] (τ b : ℂ)
    (M B R C : ℝ) (hm' : (m:ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : 1 + R ≤ Real.exp C)
    (hn : ∀ f : Multiplicative (Idx → ZMod N), ‖latticeNode (fun i : Idx => sepZ τ b i.1 i.2) f‖ ≤ R)
    (hb : Real.exp (-B) ≤ ((N/m:ℕ):ℝ) * ‖b‖ * min 1 |b.im|) :
    let S := rectSubgroup hm H
    let A := sampleJets (latticePair S) (latticeNode (fun i : Idx => sepZ τ b i.1 i.2)) m
    ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ,
      T * A = 1 ∧ A * T = 1 ∧ (∀ p f, ‖A p f‖ ≤ Real.exp (m * C)) ∧
      ∀ f p, ‖T f p‖ ≤ Real.exp (m * (2 * (M+B) + 0 + C)) := by
  classical
  intro S A
  have card : Fintype.card (Multiplicative (Idx → ZMod N)) =
      m * Fintype.card (Multiplicative S) := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Idx → ZMod N) ≃ _), Fintype.card_congr (Multiplicative.toAdd : Multiplicative S ≃ _)]
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← rectSubgroup_index hm H]
    exact S.index_mul_card.symm
  obtain ⟨e,he⟩ := enumerate_fibres (latticePair S) m card (latticePair_mul S) (latticePair_sep S)
  have key (a) : (e.symm a).1.val = latticePair S a := by
    simpa using (he (e.symm a).1 (e.symm a).2).symm
  refine conditioned_sampling (latticePair S) _ m card (latticePair_mul S) (latticePair_sep S)
    Finset.univ (fun _ a => (e.symm a).2) 2 (M+B) 0 B R C
    (hm'.trans (Real.exp_le_exp.mpr (by linarith))) (by positivity) le_rfl hB hR hC hr
    ?_ hn (by simp) (by simp) ?_ ?_
  · simp only [Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro f a b' h₁ h₂ heq hne
    exact False.elim (hne (e.symm.injective (Prod.ext
      (Subtype.ext ((key a).trans (h₁.symm.trans (h₂.trans (key b').symm)))) heq)))
  · intro f a hfa ha
    exact hb.trans (rect_sep hm H τ b f a hfa ha)
#print axioms rect_sampling
end Q484.Tensor



