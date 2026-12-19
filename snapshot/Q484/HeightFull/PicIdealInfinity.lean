import Q484.HeightFull.ActionParameterIdeal

namespace Q484.HeightFull
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R]

private theorem picIdealResidueRatio (n d : R) (c : ResidueField R)
    (hd : residue R d ≠ 0) (hc : c ≠ 0) (eq : residue R n = residue R d * c) :
    ∃ w : R, IsUnit w ∧ residue R w = c ∧ d*w = n := by
  obtain ⟨v,hv⟩ := (residue_ne_zero_iff_isUnit d).mp hd
  have h : d*((v⁻¹).val*n) = n := by
    have hi : v.val * (v⁻¹).val = 1 := v.val_inv
    rw [← hv,← mul_assoc,hi,one_mul]
  have e : residue R ((v⁻¹).val*n) = c := by
    apply mul_left_cancel₀ hd
    rw [← map_mul,h,eq]
  exact ⟨_,(residue_ne_zero_iff_isUnit _).mp (e.symm ▸ hc),e,h⟩

/-- On Q=[-s:1:z] at the origin, the lines through T=(t,h) and Q or -Q
give respectively s F(P,T) at P=Q, and F(P,T)/s at P+T=Q.
X is the abscissa of P+T in the first calculation. -/
theorem picIdealInfinity [IsDomain R] (s z a b t h u v X : R)
    (cubic : z = (-s)^3 + a*(-s)*z^2 + b*z^3)
    (hs : residue R s = 0) (hz : residue R z = 0)
    (generic : residue R u ≠ residue R t) (special : residue R X = residue R t)
    (param : s ≠ 0) :
    Ideal.span ({-s,z} : Set R) = Ideal.span ({s} : Set R) ∧
    (-s-t*z) ≠ 0 ∧ u-X ≠ 0 ∧ u*z+s ≠ 0 ∧
    (∃ c : R, IsUnit c ∧ residue R c = 1 ∧
      (-s-t*z)*(u-X)*c = s*(-(v+h)*(-s-t*z)-(u-t)*(1-h*z))) ∧
    (∃ d : R, IsUnit d ∧ residue R d = residue R u-residue R t ∧
      s*(-s-t*z)*(u*z+s)*d = z*(-(v+h)*(-s-t*z)-(u-t)*(-1-h*z))) := by
  have hb : residue R (1+a*s*z-b*z^2) ≠ 0 := by simp [hs,hz]
  obtain ⟨w,_,hw,ew⟩ := picIdealResidueRatio (-1) (1+a*s*z-b*z^2) (-1) hb
    (by simp) (by simp [hs,hz])
  have ez : z = s^3*w := by
    apply mul_left_cancel₀ ((residue_ne_zero_iff_isUnit _).mp hb).ne_zero
    linear_combination cubic - s^3*ew
  let l := -1-t*s^2*w
  let k := u*s^2*w+1
  have el : -s-t*z = s*l := by unfold l; rw [ez]; ring
  have ek : u*z+s = s*k := by unfold k; rw [ez]; ring
  have hl : residue R l = -1 := by simp [l,hs]
  have hk : residue R k = 1 := by simp [k,hs]
  have hx : residue R (u-X) ≠ 0 := by rw [map_sub,special]; exact sub_ne_zero.mpr generic
  have nl : l ≠ 0 := ((residue_ne_zero_iff_isUnit _).mp (by rw [hl]; simp)).ne_zero
  have nk : k ≠ 0 := ((residue_ne_zero_iff_isUnit _).mp (by rw [hk]; simp)).ne_zero
  refine ⟨?_,el.symm ▸ mul_ne_zero param nl,((residue_ne_zero_iff_isUnit _).mp hx).ne_zero,
    ek.symm ▸ mul_ne_zero param nk,?_,?_⟩
  · simpa only [neg_neg] using actionParameterIdeal (-s) z a b cubic
      ((residue_ne_zero_iff_isUnit _).mp (by simp [hz]))
  · obtain ⟨c,ic,hc,ec⟩ := picIdealResidueRatio
      (-(v+h)*(-s-t*z)-(u-t)*(1-h*z)) (l*(u-X)) 1
      (by rw [map_mul,hl]; exact mul_ne_zero (by simp) hx) one_ne_zero
      (by simp [hs,hz,hl,special])
    refine ⟨c,ic,hc,?_⟩
    rw [← ec,el]
    ring
  · obtain ⟨d,id',hd,ed⟩ := picIdealResidueRatio
      (w*(-(v+h)*(-s-t*z)-(u-t)*(-1-h*z))) (l*k) (residue R u-residue R t)
      (by simp [hl,hk]) (sub_ne_zero.mpr generic)
      (by simp [hs,hz,hl,hk,hw])
    refine ⟨d,id',hd,?_⟩
    calc
      _ = s^3 * (l*k*d) := by rw [el,ek]; ring
      _ = _ := by rw [ed,← mul_assoc,← ez]

#print axioms picIdealInfinity
end Q484.HeightFull
