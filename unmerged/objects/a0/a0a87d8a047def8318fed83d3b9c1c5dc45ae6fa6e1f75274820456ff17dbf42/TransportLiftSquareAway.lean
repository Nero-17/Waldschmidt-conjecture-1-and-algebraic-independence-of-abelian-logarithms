import Q484.CrystalFull.TransportLiftSquareNil
namespace Q484.Crystal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
set_option maxHeartbeats 1000000

theorem transport_away_change (x y : R) [IsLocalization.Away x S]
    (unit : IsUnit (algebraMap R S y)) (h : ∃ n : ℕ, x ∣ y^n) :
    IsLocalization.Away y S := by
  obtain ⟨m,z,hz⟩ := h
  refine ⟨⟨?_,?_,?_⟩⟩
  · rintro ⟨_,n,rfl⟩
    change IsUnit (algebraMap R S (y^n))
    rw [map_pow]
    exact unit.pow n
  · intro a
    obtain ⟨⟨b,⟨_,n,rfl⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers x) a
    change a * algebraMap R S (x^n) = algebraMap R S b at hb
    refine ⟨(b*z^n,⟨y^(m*n),m*n,rfl⟩),?_⟩
    change a * algebraMap R S (y^(m*n)) = algebraMap R S (b*z^n)
    rw [pow_mul,hz,mul_pow,map_mul,← mul_assoc,hb,map_mul]
  · intro a b e
    obtain ⟨⟨_,n,rfl⟩,h⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) S).mp e
    change x^n * a = x^n * b at h
    refine ⟨⟨y^(m*n),m*n,rfl⟩,?_⟩
    change y^(m*n) * a = y^(m*n) * b
    rw [pow_mul,hz,mul_pow,mul_comm (x^n),mul_assoc,h,mul_assoc]

theorem transport_away_nil (x y u : R) [IsLocalization.Away x S]
    (hu : IsUnit u) (h : IsNilpotent (x - y^3*u)) : IsLocalization.Away y S := by
  apply transport_away_change x
  · have hn := h.neg.map (algebraMap R S)
    have he := hn.isUnit_add_left_of_commute (IsLocalization.Away.algebraMap_isUnit x)
      (Commute.all _ _)
    rw [← map_add,neg_sub,add_sub_cancel,map_mul,map_pow] at he
    rw [pow_succ] at he
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left he)
  · have hq := h.map (Ideal.Quotient.mk (Ideal.span {x}))
    rw [map_sub,map_mul,map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton x)),zero_sub] at hq
    obtain ⟨n,hn⟩ := hq.neg
    rw [neg_neg,mul_pow] at hn
    refine ⟨3*n,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
    rw [pow_mul,map_pow,map_pow]
    exact ((hu.map (Ideal.Quotient.mk (Ideal.span {x}))).pow n).mul_left_cancel
      (by rw [mul_comm,hn,mul_zero])
#print axioms transport_away_nil
end Q484.Crystal



