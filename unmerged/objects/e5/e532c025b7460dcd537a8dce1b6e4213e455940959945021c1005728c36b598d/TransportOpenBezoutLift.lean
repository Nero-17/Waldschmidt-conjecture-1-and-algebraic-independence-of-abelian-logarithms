import Q484.Crystal.Clopen
namespace Q484.Crystal
variable (O : Type*) [CommRing O] [IsLocalRing O] {R S : Type*}
  [CommRing R] [CommRing S] [Algebra O R]
set_option maxHeartbeats 1200000

theorem transport_open_coprime_map (c d : R) (hfin : Module.Finite O (R ⧸ Ideal.span {c}))
    (f : R →+* S) (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O))
    (h : IsCoprime (f c) (f d)) : IsCoprime c d := by
  obtain ⟨x,y,hxy⟩ := h
  obtain ⟨a,rfl⟩ := hf x
  obtain ⟨b,rfl⟩ := hf y
  have he : a*c + b*d - 1 ∈ Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) := by
    apply hk
    change f _ = 0
    rw [map_sub,map_add,map_mul,map_mul,map_one,hxy,sub_self]
  let D := R ⧸ Ideal.span {c}
  let q := Ideal.Quotient.mkₐ O (Ideal.span {c} : Ideal R)
  have hc : q c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hu : IsUnit (q (b*d)) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
    apply Ideal.mem_sInf.mpr
    intro J hJ
    have : J.IsMaximal := hJ.2
    have hm : J.comap (algebraMap O D) = IsLocalRing.maximalIdeal O :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap O D)
          (Algebra.IsIntegral.isIntegral (R := O) (A := D)) J)
    have hl : Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) ≤ J.comap q.toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change q (algebraMap O R r) ∈ J
      rw [q.commutes]
      exact hm.ge hr
    have hj : q (a*c + b*d - 1) ∈ J := hl he
    simpa only [map_sub,map_add,map_mul,hc,mul_zero,zero_add,map_one] using hj
  obtain ⟨u,hu⟩ := hu.exists_left_inv
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective u
  have heq : 1-v*(b*d) ∈ Ideal.span ({c} : Set R) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    change q v = u at hv
    rw [map_sub,map_one,map_mul,hv,hu,sub_self]
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp heq
  exact ⟨w,v*b,by rw [mul_comm w,← hw,mul_assoc v,sub_add_cancel]⟩

theorem transport_open_coprime (c d : R) (hfin : Module.Finite O (R ⧸ Ideal.span {c}))
    (h : IsCoprime (Ideal.Quotient.mk (Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O)) c)
      (Ideal.Quotient.mk (Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O)) d)) :
    IsCoprime c d := by
  exact transport_open_coprime_map O c d hfin _ Ideal.Quotient.mk_surjective
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mp hx) h

#print axioms transport_open_coprime
end Q484.Crystal
