import Q484.HeightFull.PicIdealFrame

namespace Q484.HeightFull
open scoped Pointwise
variable {R : Type*} [CommRing R]

private theorem picIdealSecantScale (c x y f : R)
    (h : Ideal.span ({x,y} : Set R) = Ideal.span ({f} : Set R)) :
    Ideal.span ({c*x,c*y} : Set R) = Ideal.span ({c*f} : Set R) := by
  have hs : ({c} : Set R) * {x,y} = {c*x,c*y} := by
    ext z
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      simp only [Set.mem_singleton_iff,Set.mem_insert_iff] at ha hb ⊢
      rcases hb with h'|h' <;> simp [ha,h']
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl)
      · exact ⟨c,rfl,x,by simp,rfl⟩
      · exact ⟨c,rfl,y,by simp,rfl⟩
  rw [← Ideal.span_singleton_mul_span_singleton,← h,Ideal.span_mul_span,hs]

private theorem picIdealSecantMatrix (p q l r m δ : R) (unit : IsUnit δ)
    (hl : l = q-m*p) (hr : r = -m*l-δ*p) :
    Ideal.span ({p,q} : Set R) = Ideal.span ({l,r} : Set R) := by
  let I := Ideal.span ({l,r} : Set R)
  let J := Ideal.span ({p,q} : Set R)
  have il : l ∈ I := Ideal.subset_span (by simp)
  have ir : r ∈ I := Ideal.subset_span (by simp)
  have jp : p ∈ J := Ideal.subset_span (by simp)
  have jq : q ∈ J := Ideal.subset_span (by simp)
  have ip : p ∈ I := by
    have h : δ*p ∈ I := by
      rw [show δ*p = -m*l-r by rw [hr]; ring]
      exact I.sub_mem (I.mul_mem_left _ il) ir
    obtain ⟨v,hv⟩ := unit
    rw [← hv] at h
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using I.mul_mem_left (↑v⁻¹ : R) h
  have iq : q ∈ I := by
    rw [show q = l+m*p by rw [hl]; ring]
    exact I.add_mem il (I.mul_mem_left _ ip)
  have jl : l ∈ J := by rw [hl]; exact J.sub_mem jq (J.mul_mem_left _ jp)
  have jr : r ∈ J := by rw [hr]; exact J.sub_mem (J.mul_mem_left _ jl) (J.mul_mem_left _ jp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ip
    · exact iq
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact jl
    · exact jr

/-- Short Weierstrass coordinates. The slope m is regular on this chart.
The unit is the secant ratio times the target frame divided by the source
frame. The equality is cleared in the local ring, including at two-torsion. -/
theorem picIdealSecant [IsDomain R] (x y u v t m a b f g : R)
    (point : y^2 = x^3+a*x+b) (marked : v^2 = u^3+a*u+b)
    (secant : 2*y*m+(t-x)*m^2 = x^2+x*t+t^2+a)
    (generic : IsUnit (t-u))
    (source : Ideal.span ({x-u,y+v} : Set R) = Ideal.span ({f} : Set R))
    (target : Ideal.span ({m^2-x-t-u,-y-m*(m^2-x-t-x)+v} : Set R) =
      Ideal.span ({g} : Set R))
    (nonzero : (m^2-x-t-u)*f ≠ 0) :
    ∃ c : R, IsUnit c ∧ (y+v-m*(x-u))*g = (m^2-x-t-u)*f*c := by
  apply picIdealUnit nonzero
  rw [← picIdealSecantScale _ _ _ _ source,← picIdealSecantScale _ _ _ _ target]
  apply picIdealSecantMatrix _ _ _ _ m (t-u) generic
  · ring
  · linear_combination marked - point + (x-u)*secant

#print axioms picIdealSecant
end Q484.HeightFull
