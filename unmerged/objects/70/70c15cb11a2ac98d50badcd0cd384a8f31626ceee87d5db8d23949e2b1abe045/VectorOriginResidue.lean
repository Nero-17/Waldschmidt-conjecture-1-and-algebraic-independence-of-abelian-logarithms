import Mathlib

namespace Q484.HeightFull
set_option maxHeartbeats 900000
theorem vectorOriginResidue {K F : Type} [Field K] [Field F] [Algebra K F]
    (s w h : F) (a b : K)
    (eqh : h = 1 - algebraMap K F a * s * w - algebraMap K F b * w^2)
    (eqw : w*h=s^3) (nh : h ≠ 0) :
    let R := Algebra.adjoin K ({s,w,h⁻¹} : Set F)
    (∀ z ∈ R, ∃ c : K, ∃ v ∈ R, z = algebraMap K F c + s*v) ∧ w/s ∈ R := by
  intro R
  have hs : s ∈ R := Algebra.subset_adjoin (by simp)
  have hw : w ∈ R := Algebra.subset_adjoin (by simp)
  have hi : h⁻¹ ∈ R := Algebra.subset_adjoin (by simp)
  let t := s^2*h⁻¹
  have ht : t ∈ R := R.mul_mem (R.pow_mem hs 2) hi
  have e : w = s*t := by
    unfold t
    rw [← mul_assoc,show s*s^2 = s^3 by ring,← eqw,mul_assoc,mul_inv_cancel₀ nh,mul_one]
  constructor
  · intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl
      · exact ⟨0,1,R.one_mem,by simp⟩
      · exact ⟨0,t,ht,by simpa using e⟩
      · refine ⟨1,(algebraMap K F a * w + algebraMap K F b * w * t) * h⁻¹,
          R.mul_mem (R.add_mem (R.mul_mem (R.algebraMap_mem a) hw)
            (R.mul_mem (R.mul_mem (R.algebraMap_mem b) hw) ht)) hi,?_⟩
        rw [map_one]
        have hh : s * (algebraMap K F a * w + algebraMap K F b * w * t) = 1-h := by
          rw [eqh,e]
          ring
        rw [← mul_assoc,hh,sub_mul,one_mul,mul_inv_cancel₀ nh]
        ring
    | algebraMap c => exact ⟨c,0,R.zero_mem,by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨c,v,hv,rfl⟩ := ix
      obtain ⟨d,u,hu,rfl⟩ := iy
      exact ⟨c+d,v+u,R.add_mem hv hu,by rw [map_add]; ring⟩
    | mul x y hx hy ix iy =>
      obtain ⟨c,v,hv,ex⟩ := ix
      obtain ⟨d,u,hu,ey⟩ := iy
      refine ⟨c*d,v*y+algebraMap K F c*u,R.add_mem (R.mul_mem hv hy)
        (R.mul_mem (R.algebraMap_mem c) hu),?_⟩
      rw [map_mul,ex,ey]
      ring
  · by_cases h₀ : s = 0
    · simpa [h₀] using R.zero_mem
    · rw [e,mul_comm s t,mul_div_cancel_right₀ _ h₀]
      exact ht

#print axioms vectorOriginResidue
end Q484.HeightFull
