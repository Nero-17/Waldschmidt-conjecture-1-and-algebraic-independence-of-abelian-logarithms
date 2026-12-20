import Q484.HeightFull.SigmaChord
open scoped NumberField
namespace Q484.Height

open Q484.HeightGrid
variable {S A X Y ζ : ℂ → ℂ}

noncomputable def coverSlope (X Y : ℂ → ℂ) (u v : ℂ) : ℂ :=
  open scoped Classical in
  if X u = X v then deriv Y v / (2*Y v) else (Y u-Y v)/(2*(X u-X v))

theorem coverSlope_eq (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (u v : ℂ) (su : S u ≠ 0) (sv : S v ≠ 0) (suv : S (u+v) ≠ 0) :
    coverSlope X Y u v = ζ (u+v)-ζ u-ζ v := by
  unfold coverSlope
  split
  · rename_i h
    obtain ⟨hn,he⟩ := sigmaChord_tangent d simple u v su sv suv h
    exact ((eq_div_iff (mul_ne_zero two_ne_zero hn)).mpr he).symm
  · rename_i h
    exact ((eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h))).mpr
      (d.cross trivial trivial su sv suv)).symm

theorem coverSlope_good {u v : ℂ} (good : GoodChord X Y u v) :
    coverSlope X Y u v = chordSlope X Y u v := by
  unfold coverSlope chordSlope
  by_cases h : u = v
  · subst u
    simp
  · rw [if_neg h, if_neg (good.2 h)]

theorem sigmaMultiply_slopes (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (z v w : ℂ) (sz : S z ≠ 0) (sv : S v ≠ 0) (sw : S w ≠ 0)
    (szv : S (z+v) ≠ 0) (svw : S (v+w) ≠ 0) (szw : S (z+w) ≠ 0)
    (szvw : S (z+v+w) ≠ 0) :
    (sigmaMultiply S z v w)⁻¹ = -coverSlope X Y z v - coverSlope X Y (z+v) w := by
  rw [coverSlope_eq d simple z v sz sv szv, coverSlope_eq d simple (z+v) w szv sw szvw]
  exact sigmaMultiply_inverse d z v w sz sv sw szv svw szw szvw

theorem sigmaMultiply_of_weierstrass (L : Type) [Field L] [Algebra L ℂ]
    (d : SlopeDisc S A X Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (z v w : ℂ) (sz : S z ≠ 0) (sv : S v ≠ 0) (sw : S w ≠ 0)
    (szv : S (z+v) ≠ 0) (svw : S (v+w) ≠ 0) (szw : S (z+w) ≠ 0)
    (szvw : S (z+v+w) ≠ 0) (g₂ : L)
    (ode : ∀ t, S t ≠ 0 → deriv Y t = 6 * X t ^ 2 - algebraMap L ℂ g₂ / 2)
    (coord : ∀ t, t ∈ ({z,v,w,z+v} : Set ℂ) → ∃ x y : L,
      algebraMap L ℂ x = X t ∧ algebraMap L ℂ y = Y t) :
    ∃ x : L, algebraMap L ℂ x = sigmaMultiply S z v w := by
  apply sigmaMultiply_algebraic L d simple z v w sz sv sw szv svw szw szvw
  intro t ht
  obtain ⟨x,y,hx,hy⟩ := coord t ht
  have st : S t ≠ 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨x,y,6*x^2-g₂/2,hx,hy,by rw [map_sub,map_mul,map_pow,map_div₀,
    map_ofNat,map_ofNat,hx,ode t st]⟩

end Q484.Height
