import Mathlib

namespace Q484.Crystal
variable {I Ω K : Type} [Field K]

/-- The two coefficients of each remaining multiplier row are constant
across the parameters of the common linear readout. -/
theorem exceptionNeroReadMono (S : Submodule K (Ω → K)) (s : Finset I)
    (a b : I → K) (u v w : Ω → K)
    (read : ∀ p q : ℕ, p + q = s.card → w * u^p * v^q ∈ S) :
    w * (∏ i ∈ s, (fun x => a i * u x + b i * v x)) ∈ S := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simpa using read 0 0 rfl
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at read
    have hu : w * u * (∏ k ∈ s, (fun x => a k * u x + b k * v x)) ∈ S := by
      apply ih
      intro p q eq
      have h := read (p+1) q (by omega)
      rw [pow_succ'] at h
      simpa only [mul_assoc] using h
    have hv : w * v * (∏ k ∈ s, (fun x => a k * u x + b k * v x)) ∈ S := by
      apply ih
      intro p q eq
      have h := read p (q+1) (by omega)
      rw [pow_succ'] at h
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    rw [Finset.prod_insert hi]
    have he : (fun x => a i * u x + b i * v x) = a i • u + b i • v := rfl
    rw [he,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
      mul_smul_comm,← mul_assoc w u,← mul_assoc w v]
    exact S.add_mem (S.smul_mem _ hu) (S.smul_mem _ hv)

#print axioms exceptionNeroReadMono

theorem exceptionNeroReadMonoRows (S : Submodule K (Ω → K)) (s : Finset I)
    (a b : Ω → I → K) (u v y w : Ω → K)
    (fixed : ∀ i ∈ s, ∃ c d : K, ∀ x, a x i = c ∧ b x i = d)
    (read : ∀ p q : ℕ, p + q = s.card → y * u^p * v^q * w ∈ S) :
    y * (∏ i ∈ s, (fun x => a x i * u x + b x i * v x)) * w ∈ S := by
  classical
  have ex : ∀ i, ∃ c d : K, i ∈ s → ∀ x, a x i = c ∧ b x i = d := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨c,d,h⟩ := fixed i hi
      exact ⟨c,d,fun _ => h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose c d hc using ex
  have hp : (∏ i ∈ s, (fun x => a x i * u x + b x i * v x)) =
      (∏ i ∈ s, (fun x => c i * u x + d i * v x)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    funext x
    rw [(hc i hi x).1,(hc i hi x).2]
  rw [hp,mul_right_comm y _ w]
  apply exceptionNeroReadMono S s c d u v (y*w)
  intro p q h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using read p q h

#print axioms exceptionNeroReadMonoRows
end Q484.Crystal
