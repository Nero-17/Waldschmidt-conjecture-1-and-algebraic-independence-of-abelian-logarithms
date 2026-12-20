import Q484.HeightFull.SigmaPeriods
namespace Q484.HeightFull
open Q484.Height
set_option maxHeartbeats 900000

theorem vectorSigmaGenerators {S : ℂ → ℂ} (periods quasi : ℤ × ℤ →+ ℂ)
    (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (zeros : ∀ z, S z = 0 ↔ ∃ v, periods v = z)
    (first : ∃ k : ℂ, k ≠ 0 ∧ ∀ z, S (z + periods (1,0)) =
      k * Complex.exp (quasi (1,0) * z) * S z)
    (second : ∃ k : ℂ, k ≠ 0 ∧ ∀ z, S (z + periods (0,1)) =
      k * Complex.exp (quasi (0,1) * z) * S z) :
    SigmaPeriods S periods quasi := by
  let P : AddSubgroup (ℤ × ℤ) := {
    carrier := {v | ∃ k : ℂ, k ≠ 0 ∧ ∀ z, S (z + periods v) =
      k * Complex.exp (quasi v * z) * S z}
    zero_mem' := ⟨1,one_ne_zero,by simp⟩
    add_mem' := by
      rintro a b ⟨k,hk,ha⟩ ⟨r,hr,hb⟩
      refine ⟨r*k*Complex.exp (quasi b * periods a),
        mul_ne_zero (mul_ne_zero hr hk) (Complex.exp_ne_zero _),?_⟩
      intro z
      rw [map_add,map_add,← add_assoc,hb,ha,mul_add,add_mul,
        Complex.exp_add,Complex.exp_add]
      ring
    neg_mem' := by
      rintro a ⟨k,hk,ha⟩
      refine ⟨k⁻¹ * Complex.exp (quasi a * periods a),
        mul_ne_zero (inv_ne_zero hk) (Complex.exp_ne_zero _),?_⟩
      intro z
      have e := ha (z-periods a)
      rw [sub_add_cancel,mul_sub,Complex.exp_sub] at e
      rw [map_neg,map_neg,← sub_eq_add_neg,neg_mul,Complex.exp_neg,e]
      have h₁ := Complex.exp_ne_zero (quasi a * z)
      have h₂ := Complex.exp_ne_zero (quasi a * periods a)
      field_simp }
  have shift (v : ℤ × ℤ) : ∃ k : ℂ, k ≠ 0 ∧ ∀ z, S (z + periods v) =
      k * Complex.exp (quasi v * z) * S z := by
    change v ∈ P
    have he : v = v.1 • ((1,0) : ℤ × ℤ) + v.2 • ((0,1) : ℤ × ℤ) := by
      ext <;> simp
    rw [he]
    exact P.add_mem (P.zsmul_mem first _) (P.zsmul_mem second _)
  have zero : S 0 = 0 := (zeros _).mpr ⟨0,map_zero periods⟩
  refine ⟨zero,one,?_,diff,shift⟩
  intro z hz
  obtain ⟨a,rfl⟩ := (zeros z).mp hz
  obtain ⟨k,hk,hs⟩ := shift a
  have left := ((diff (0 + periods a)).hasDerivAt).comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).add_const (periods a))
  have right := ((((hasDerivAt_id' (0:ℂ)).const_mul (quasi a)).cexp).const_mul k).mul
    (diff 0).hasDerivAt
  change HasDerivAt (fun x => S (x + periods a)) _ 0 at left
  rw [show (fun x => S (x + periods a)) = _ from funext hs] at left
  have eq := left.unique right
  simp [zero,one] at eq
  exact eq.trans_ne hk

#print axioms vectorSigmaGenerators
end Q484.HeightFull
