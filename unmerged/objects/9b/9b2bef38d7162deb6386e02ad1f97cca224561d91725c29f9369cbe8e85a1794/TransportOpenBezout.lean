import Q484.Crystal.TraceTransportFrobBasis

namespace Q484.Crystal
variable {O : Type*} [CommRing O]

private theorem transport_open_bezout_aux {R : Type*} [CommRing R]
    {z t b a : R} (ha : IsUnit a) (h : b - a ∈ Ideal.span ({z,t} : Set R))
    (ht : z ∣ t ^ 3) : IsCoprime z b := by
  let I := Ideal.span ({z,b} : Set R)
  have hz : z ∈ I := Ideal.subset_span (by simp)
  have hb : b ∈ I := Ideal.subset_span (by simp)
  have ht' : t ∈ I.radical := ⟨3, I.mem_of_dvd ht hz⟩
  have hi : Ideal.span ({z,t} : Set R) ≤ I.radical := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.le_radical hz
    · exact ht'
  have ha' : a ∈ I.radical := by
    simpa using I.radical.sub_mem (Ideal.le_radical hb) (hi h)
  obtain ⟨n, hn⟩ := ha'
  have hone : (1 : R) ∈ I := by rw [I.eq_top_of_isUnit_mem hn (ha.pow n)]; trivial
  exact Ideal.mem_span_pair.mp hone

theorem transport_open_bezout (W : WeierstrassCurve.Affine O) (B : pdInfinityRing W)
    {a : O} (ha : IsUnit a)
    (h : B - algebraMap O _ a ∈ Ideal.span ({traceFrobZ W,traceFrobT W} : Set (pdInfinityRing W))) :
    IsCoprime (traceFrobZ W) B := by
  apply transport_open_bezout_aux (ha.map (algebraMap O (pdInfinityRing W))) h
  have eq := trace_transport_frob_basis_infinity W
  let V := W.map (algebraMap O (pdInfinityRing W))
  let t := traceFrobT W
  let z := traceFrobZ W
  refine ⟨1 + V.a₁*t + V.a₃*z - V.a₂*t^2 - V.a₄*t*z - V.a₆*z^2, ?_⟩
  change pdInfinityEq V t z = 0 at eq
  simp only [pdInfinityEq, Algebra.algebraMap_self_apply] at eq
  change t ^ 3 = z * _
  linear_combination -eq

end Q484.Crystal


