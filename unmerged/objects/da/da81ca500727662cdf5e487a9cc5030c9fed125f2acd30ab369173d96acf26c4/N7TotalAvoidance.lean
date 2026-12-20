import Q484.SignedFull.ScaledSampling
import Q484.Scales.Paper

namespace Q484.Signed
open Q484.Height Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter
open scoped Classical

theorem n7TotalAvoidance {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {F : ℕ → Set (κ → ℤ)} {P : ℕ → Finset ℕ}
    {b d p k : ℕ} {j q : ℕ → ℕ} (hb : 0 < b) (hj : ∀ᶠ i in atTop, j i < d)
    (hk : 0 < k) (primes : ∀ t, ∀ l ∈ P t, Nat.Prime l)
    (hs : ∀ᶠ i in atTop, ConditionedAt e x (F i) (P i) p k
      (stageSize d (level b d i) (j i)) (q i)) :
    ∃ m a : ℕ → ℕ, PaperScale m (fun t => degree b t (j t)) ∧
      (∀ t, NeZero (m t ^ k)) ∧ (∀ t, a t ∣ m t ^ k) ∧
      (∀ t, ∀ l : ↥(P t), l.val ∣ m t ^ k) ∧
      (a =ᶠ[atTop] q) ∧ ∀ᶠ t in atTop, m t = sampledIndex (F t) (P t) (a t) ∧
        ConditionedAt e x (F t) (P t) p k (stageSize d (level b d t) (j t)) (a t) := by
  let good := fun i => ConditionedAt e x (F i) (P i) p k
      (stageSize d (level b d i) (j i)) (q i)
  let m := fun t => if good t then sampledIndex (F t) (P t) (q t) else ∏ l ∈ P t, l
  let a := fun t => if good t then q t else 1
  have eqm : m =ᶠ[atTop] (fun t => sampledIndex (F t) (P t) (q t)) :=
    hs.mono fun _ h => if_pos h
  have valid (t : ℕ) : NeZero (m t ^ k) ∧ a t ∣ m t ^ k ∧ ∀ l : ↥(P t), l.val ∣ m t ^ k := by
    by_cases h : good t
    · simp only [m,a,if_pos h]
      obtain ⟨_,_,_,_,_,pos,hq,hd,_⟩ := h
      exact ⟨⟨pos.ne'⟩,hq,hd⟩
    · simp only [m,a,if_neg h]
      have hp := Finset.prod_pos (s := P t) (f := id) (fun i hi => (primes t i hi).pos)
      exact ⟨⟨(pow_pos hp k).ne'⟩,one_dvd _,fun l =>
        dvd_pow (Finset.dvd_prod_of_mem (fun i => i) l.property) hk.ne'⟩
  refine ⟨m,a,?_,fun t => (valid t).1,fun t => (valid t).2.1,fun t => (valid t).2.2,hs.mono (fun _ h => if_pos h),?_⟩
  · have scale := conditioned_scales hb hj hs
    refine ⟨scale.m_top.congr' eqm.symm,scale.D_top,?_,?_⟩
    · exact scale.log_R.congr' (eqm.symm.mono fun _ h => by simp only [h]) EventuallyEq.rfl
    · exact scale.log_D.congr' EventuallyEq.rfl (eqm.symm.mono fun _ h => by simp only [h])
  · filter_upwards [hs] with t ht
    have h : good t := ht
    simp only [m,a,if_pos h,ht,and_self]

#print axioms n7TotalAvoidance
end Q484.Signed

