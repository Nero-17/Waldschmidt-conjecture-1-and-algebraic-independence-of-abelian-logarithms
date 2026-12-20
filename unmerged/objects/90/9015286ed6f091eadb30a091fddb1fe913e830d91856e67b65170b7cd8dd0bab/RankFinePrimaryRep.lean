import Mathlib

namespace Q484.Height
open scoped TensorProduct

theorem rankFinePrimaryRep (p : ℕ) [hp : Fact p.Prime] (T : Type) [AddCommGroup T] [Finite T]
    (x : ℤ_[p] ⊗[ℤ] T) :
    ∃ t : T, (∃ b : ℕ, p^b • t = 0) ∧ (1 : ℤ_[p]) ⊗ₜ[ℤ] t = x := by
  obtain ⟨n,m,hm,ec⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := T)).ne' p hp.out.ne_one
  have unit : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hm))
  let j := TensorProduct.mk ℤ ℤ_[p] T 1
  suffices ∃ t : T, p^n • t = 0 ∧ j t = x by
    obtain ⟨t,h,e⟩ := this
    exact ⟨t,⟨n,h⟩,e⟩
  induction x using TensorProduct.inductionOn with

  | add x y hx hy =>
    obtain ⟨t,ht,et⟩ := hx
    obtain ⟨u,hu,eu⟩ := hy
    exact ⟨t+u, by rw [smul_add,ht,hu,add_zero],by rw [map_add,et,eu]⟩
  | tmul a t =>
    obtain ⟨v,hv⟩ := (show (m : ℤ_[p]) ∣ a from unit.dvd)
    have ht : p^n • (m • t) = 0 := by rw [← mul_smul,← ec]; exact card_nsmul_eq_zero'
    have hj : p^n • j (m • t) = 0 := by rw [← map_nsmul,ht,map_zero]
    refine ⟨v.appr n • (m • t), by rw [smul_comm,ht,smul_zero],?_⟩
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n v)
    have approx (z : ℤ_[p] ⊗[ℤ] T) (hj : p^n • z = 0) : v • z = v.appr n • z := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul, hb,
        mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hj, smul_zero]
    rw [map_nsmul, ← approx _ hj, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← mul_smul,
      mul_comm, ← hv]
    change a • ((1 : ℤ_[p]) ⊗ₜ[ℤ] t) = _
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

#print axioms rankFinePrimaryRep
end Q484.Height




