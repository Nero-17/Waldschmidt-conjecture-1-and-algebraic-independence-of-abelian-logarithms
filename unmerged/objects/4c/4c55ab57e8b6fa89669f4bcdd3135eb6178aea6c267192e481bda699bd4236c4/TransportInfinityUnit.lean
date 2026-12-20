import Q484.CrystalFull.TransportInfinityResidue

namespace Q484.Crystal
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 1700000

theorem transport_coprime_nil {A : Type*} [CommRing A] (x z b c u v : A)
    (hc : IsUnit c) (he : b = c + u*x + v*z) (hd : z ∣ x^3) : IsCoprime z b := by
  let I := Ideal.span ({z} : Set A)
  let q := Ideal.Quotient.mk I
  have hz : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hx : (q x)^3 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hc
  let a := r*(1-r*u*x+(r*u*x)^2)
  have e : q (1-a*b) = 0 := by
    rw [he]
    simp only [a,map_sub,map_mul,map_one,map_add,map_pow,hz,mul_zero,add_zero]
    have hh := congrArg q hr
    rw [map_mul,map_one] at hh
    linear_combination -(1-q r*q u*q x+(q r*q u*q x)^2)*hh - (q r*q u)^3*hx
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp
    (show 1-a*b ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp e)
  exact ⟨s,a,by rw [mul_comm s,← hs,sub_add_cancel]⟩

theorem transport_infinity_unit (f : K →ₐ[k] LaurentSeries k)
    (x z : K) (hx : 0 < (f x).order) (hz : 0 < (f z).order)
    (b : K) (hb : b ∈ Algebra.adjoin k ({x,z} : Set K)) (hn : (f b).coeff 0 ≠ 0)
    (hd : x^3/z ∈ Algebra.adjoin k ({x,z} : Set K)) :
    let S := Algebra.adjoin k ({x,z} : Set K)
    IsCoprime (⟨z,Algebra.subset_adjoin (by simp)⟩ : S) (⟨b,hb⟩ : S) := by
  intro S
  obtain ⟨u,v,he⟩ := transport_infinity_residue f x z hx hz b hb
  have nz : z ≠ 0 := by intro h; rw [h,map_zero,HahnSeries.order_zero] at hz; omega
  refine transport_coprime_nil (⟨x,Algebra.subset_adjoin (by simp)⟩ : S) _ _
    (algebraMap k S ((f b).coeff 0)) u v ((isUnit_iff_ne_zero.mpr hn).map _)
    (Subtype.ext he) ⟨⟨_,hd⟩,?_⟩
  apply Subtype.ext
  change x^3 = z*(x^3/z)
  rw [mul_div_cancel₀ _ nz]

end Q484.Crystal
