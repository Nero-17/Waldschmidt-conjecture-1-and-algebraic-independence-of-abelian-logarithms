import Q484.HeightFull.PicGeoIdeal
import Q484.HeightFull.PicIdealFrame

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry IsLocalRing
open Q484.AddChange Q484.AddSection Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

private theorem picIdealCancelMember (I : Ideal R) {x a : R} (ha : IsUnit a)
    (h : a*x ∈ I) : x ∈ I := by
  obtain ⟨u,rfl⟩ := ha
  have hi : (u⁻¹).val*u.val = 1 := u.inv_val
  simpa only [← mul_assoc,hi,one_mul] using I.mul_mem_left (u⁻¹).val h

/-- The point Q=(x,y) specializes to -r. The chord through Q and r=(u,v)
passes through -(Q+r)=[-s:-1:z]. The two affine generators at -r
generate the same ideal as the origin parameter at Q+r. -/
theorem picIdealTranslate (x y u v a b s z : R)
    (point : y^2 = x^3+a*x+b) (marked : v^2 = u^3+a*u+b)
    (cubic : z = (-s)^3 + a*(-s)*z^2 + b*z^3)
    (hs : residue R s = 0) (hz : residue R z = 0) (param : s ≠ 0)
    (hx : residue R x = residue R u) (hy : residue R y = -residue R v)
    (smooth : residue R (-v-v) ≠ 0 ∨ residue R (3*u^2+a) ≠ 0)
    (diff : y-v ≠ 0)
    (line : (1+v*z)*(x-u) = (s+u*z)*(y-v)) :
    Ideal.span ({x-u,y+v} : Set R) = Ideal.span ({-s,z} : Set R) := by
  have he := actionParameterIdeal (-s) z a b cubic
    ((residue_ne_zero_iff_isUnit _).mp (by simp [hz]))
  rw [neg_neg] at he
  have div : s ∣ z := Ideal.mem_span_singleton.mp (by rw [← he]; exact Ideal.subset_span (by simp))
  obtain ⟨k,hk⟩ := div
  have ek : k = s^2*(-1-a*k^2+b*k^3) := by
    apply mul_left_cancel₀ param
    rw [hk] at cubic
    linear_combination cubic
  have rk : residue R k = 0 := by
    calc
      _ = residue R (s^2*(-1-a*k^2+b*k^3)) := congrArg (residue R) ek
      _ = 0 := by simp [hs]
  have ha : IsUnit (1+v*z) := (residue_ne_zero_iff_isUnit _).mp (by simp [hz])
  have hb : IsUnit (1+u*k) := (residue_ne_zero_iff_isUnit _).mp (by simp [rk])
  have h₁ : (1+v*z)*(x-u) = (1+u*k)*(y-v)*s := by rw [line,hk]; ring
  have h₂ : (1+v*z)*(y+v) = (1+u*k)*(x^2+x*u+u^2+a)*s := by
    apply mul_left_cancel₀ diff
    calc
      _ = (1+v*z)*(x-u)*(x^2+x*u+u^2+a) := by
        linear_combination (1+v*z)*point - (1+v*z)*marked
      _ = _ := by rw [h₁]; ring
  rw [he]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    have hmem : s ∈ Ideal.span ({s} : Set R) := Ideal.subset_span (by simp)
    intro q hq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl
    · apply picIdealCancelMember _ ha
      rw [h₁]
      exact Ideal.mul_mem_left _ _ hmem
    · apply picIdealCancelMember _ ha
      rw [h₂]
      exact Ideal.mul_mem_left _ _ hmem
  · rw [Ideal.span_singleton_le_iff_mem]
    rcases smooth with hv|hu
    · have unit : IsUnit (y-v) := (residue_ne_zero_iff_isUnit _).mp (by
        rw [map_sub,hy]; simpa only [map_sub,map_neg] using hv)
      apply picIdealCancelMember _ (hb.mul unit)
      rw [← h₁]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · have unit : IsUnit (x^2+x*u+u^2+a) := (residue_ne_zero_iff_isUnit _).mp (by
        convert hu using 1
        simp only [map_add,map_mul,map_pow,map_ofNat,hx]
        ring)
      apply picIdealCancelMember _ (hb.mul unit)
      rw [← h₂]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    {e : C.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e] {b₀ : K}

theorem picIdealTranslateFrame (i : PicGeoIdeal e b₀)
    (hi : i.V ≠ actionPolarAway C 0) (hw : i.V ≤ e ⁻¹ᵁ U K 1)
    (ρ : Γ((vectorOpen C i.V).left, ⊤) →+* R)
    (x y u v a b s z : R)
    (sx : ρ ((vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 0)) = -s)
    (sz : ρ ((vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 2)) = z)
    (point : y^2 = x^3+a*x+b) (marked : v^2 = u^3+a*u+b)
    (cubic : z = (-s)^3 + a*(-s)*z^2 + b*z^3)
    (hs : residue R s = 0) (hz : residue R z = 0) (param : s ≠ 0)
    (hx : residue R x = residue R u) (hy : residue R y = -residue R v)
    (smooth : residue R (-v-v) ≠ 0 ∨ residue R (3*u^2+a) ≠ 0)
    (diff : y-v ≠ 0) (line : (1+v*z)*(x-u) = (s+u*z)*(y-v)) :
    Ideal.span ({x-u,y+v} : Set R) = Ideal.span ({ρ i.f} : Set R) := by
  obtain ⟨_,h,_⟩ := i.hs.2.resolve_left (fun g => hi g.1)
  have ht := picIdealRestrict ρ h
  rw [sx,sz] at ht
  exact (picIdealTranslate x y u v a b s z point marked cubic hs hz param hx hy
    smooth diff line).trans ht

/-- The complementary frame has generator 1 and the affine point ideal
becomes the unit ideal whenever the reduction differs from -r. -/
theorem picIdealTranslateAway (i : PicGeoIdeal e b₀)
    (hi : i.V = actionPolarAway C 0) (ρ : Γ((vectorOpen C i.V).left, ⊤) →+* R)
    (x y u v : R)
    (away : residue R x ≠ residue R u ∨ residue R y ≠ -residue R v) :
    Ideal.span ({x-u,y+v} : Set R) = Ideal.span ({ρ i.f} : Set R) := by
  have one : i.f = 1 := by
    rcases i.hs.2 with h|⟨_,_,ho,_⟩
    · exact h.2
    · have hzero := ho.1
      rw [hi] at hzero
      have hn := (actionPolarAwayMem C 0 0).mp hzero
      rw [map_zero] at hn
      exact (hn rfl).elim
  rw [one,map_one,Ideal.span_singleton_eq_top.mpr isUnit_one]
  rcases away with hx|hy
  · have hu : IsUnit (x-u) := (residue_ne_zero_iff_isUnit _).mp (by
      rw [map_sub]; exact sub_ne_zero.mpr hx)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hu
  · have hu : IsUnit (y+v) := (residue_ne_zero_iff_isUnit _).mp (by
      rw [map_add]; exact fun h => hy (eq_neg_of_add_eq_zero_left h))
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hu

#print axioms picIdealTranslateFrame
#print axioms picIdealTranslateAway
end Q484.HeightFull
