import Q484.CrystalFull.TransportGraphRestrict

namespace Q484.Crystal
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2000000

theorem transport_open_fraction (R : Subalgebra k K) (d : R) (hd : d ≠ 0) (z : K)
    (hz : z ∈ transportOpen R (d:K)) :
    ∃ n : ℕ, z * (d:K)^n ∈ R := by
  let S : Subalgebra k K := {
    carrier := {z | ∃ n : ℕ, z * (d:K)^n ∈ R}
    zero_mem' := ⟨0,by simp⟩
    one_mem' := ⟨0,by simp⟩
    algebraMap_mem' a := ⟨0,by simpa using R.algebraMap_mem a⟩
    add_mem' := by
      rintro a b ⟨n,ha⟩ ⟨m,hb⟩
      refine ⟨n+m,?_⟩
      rw [add_mul,pow_add,← mul_assoc,mul_comm ((d:K)^n) ((d:K)^m),← mul_assoc]
      exact R.add_mem (R.mul_mem ha (R.pow_mem d.property m))
        (R.mul_mem hb (R.pow_mem d.property n))
    mul_mem' := by
      rintro a b ⟨n,ha⟩ ⟨m,hb⟩
      refine ⟨n+m,?_⟩
      rw [pow_add,mul_mul_mul_comm]
      exact R.mul_mem ha hb }
  have sub : transportOpen R (d:K) ≤ S := by
    apply sup_le
    · intro a ha
      exact ⟨0,by simpa using ha⟩
    · apply Algebra.adjoin_le
      intro a ha
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨1,by rw [pow_one,inv_mul_cancel₀ (show (d:K) ≠ 0 from fun h => hd (Subtype.ext h))]
                  exact R.one_mem⟩
  exact sub hz

theorem transport_open_localization (R : Subalgebra k K) (d : R) (hd : d ≠ 0) :
    let S := transportOpen R (d:K)
    let i : R →ₐ[k] S := Subalgebra.inclusion le_sup_left
    letI : Algebra R S := i.toRingHom.toAlgebra
    IsLocalization.Away d S := by
  intro S i
  letI : Algebra R S := i.toRingHom.toAlgebra
  have h : (d:K) ≠ 0 := fun e => hd (Subtype.ext e)
  have hu : IsUnit (algebraMap R S d) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(d:K)⁻¹,?_⟩,Subtype.ext (mul_inv_cancel₀ h)⟩
    exact (show Algebra.adjoin k ({(d:K)⁻¹} : Set K) ≤ S from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_singleton _))
  refine ⟨⟨?_,?_,?_⟩⟩
  · rintro ⟨_,n,rfl⟩
    change IsUnit (algebraMap R S (d^n))
    rw [map_pow]
    exact hu.pow n
  · intro x
    obtain ⟨n,hn⟩ := transport_open_fraction R d hd x.val x.property
    refine ⟨(⟨_,hn⟩,⟨d^n,n,rfl⟩),?_⟩
    apply Subtype.ext
    change x.val * ((d^n:R):K) = x.val * (d:K)^n
    rw [Subalgebra.coe_pow]
  · intro a b hab
    have he : a = b := Subtype.ext (congrArg (fun x : S => (x:K)) hab)
    exact ⟨1,by rw [he]⟩

end Q484.Crystal


