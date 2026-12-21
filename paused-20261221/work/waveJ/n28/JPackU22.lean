import JActualU22

namespace Q484.Curve
variable {A V X Y : Type*} [AddCommGroup A] [AddCommGroup V] [AddCommGroup Y]
variable (K : Type*) [Field K] [CharZero K] [Module K V]

theorem torsion_projection_commonZeros (Γ : AddSubgroup A) (f : X → A)
    (L : A →+ V) (q : A →+ Y) (hH : (q.ker : Set A) ⊆ logPreimage Γ L K) :
    {x : X | ∃ n : ℕ, 0 < n ∧ n • q (f x) = 0} ⊆ commonZeros Γ f L K := by
  rw [commonZeros_eq]
  rintro x ⟨n,hn,he⟩
  have hm : n • f x ∈ q.ker := by rw [AddMonoidHom.mem_ker, map_nsmul, he]
  have hs : L (n • f x) ∈ Submodule.span K (L '' (Γ : Set A)) := hH hm
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul K] at hs
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht := (Submodule.span K (L '' (Γ : Set A))).smul_mem (n : K)⁻¹ hs
  change L (f x) ∈ Submodule.span K (L '' (Γ : Set A))
  simpa only [smul_smul, inv_mul_cancel₀ hnK, one_smul] using ht

theorem quotient_torsion_commonZeros (Γ H : AddSubgroup A) (f : X → A)
    (L : A →+ V) (hH : (H : Set A) ⊆ logPreimage Γ L K) :
    {x : X | ∃ n : ℕ, 0 < n ∧ n • QuotientAddGroup.mk' H (f x) = 0} ⊆
      commonZeros Γ f L K := by
  apply torsion_projection_commonZeros K Γ f L (QuotientAddGroup.mk' H)
  rwa [QuotientAddGroup.ker_mk']

end Q484.Curve
