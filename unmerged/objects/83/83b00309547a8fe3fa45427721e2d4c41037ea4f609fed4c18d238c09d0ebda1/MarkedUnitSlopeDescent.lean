import Q484.HeightFull.MarkedUnitWindows
import Q484.HeightFull.MarkedUnitInverse
import Q484.HeightFull.ChartSlopeDisc

namespace Q484.Height.MarkedUnit
open Q484.HeightGrid
variable {F G L : Type} [Field F] [AddCommGroup G] [NormedField L]
    (σ : F →+* ℂ) (τ : F →+* L)

theorem slopeSquare_descent (m x y z : F)
    (h : σ m ^ 2 = σ x + σ y + σ z) : m^2 = x+y+z := by
  apply σ.injective
  rw [map_pow,map_add,map_add,h]

theorem slopePair_descent {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (z w : ℂ) (sz : S z ≠ 0) (sw : S w ≠ 0) (sp : S (z+w) ≠ 0)
    (sn : S (z+ -w) ≠ 0) (hx : X z ≠ X w)
    (ex : X (-w) = X w) (ey : Y (-w) = -Y w)
    (x q y r m n : F) (ax : σ x = X z) (aq : σ q = X w)
    (ay : σ y = Y z) (ar : σ r = Y w)
    (am : σ m = ζ (z+w) - ζ z - ζ w) (an : σ n = ζ (z+ -w) - ζ z - ζ (-w)) :
    x ≠ q ∧ m = (y-r)/(2*(x-q)) ∧ n = (y+r)/(2*(x-q)) := by
  have hw : S (-w) ≠ 0 := by rw [d.odd w trivial]; exact neg_ne_zero.mpr sw
  have e := d.cross trivial trivial sz hw sn
  rw [ex,ey,sub_neg_eq_add] at e
  refine ⟨fun eq => hx (ax.symm.trans ((congrArg σ eq).trans aq)),σ.injective ?_,σ.injective ?_⟩
  · rw [map_div₀,map_sub,map_mul,map_ofNat,map_sub,ax,aq,ay,ar,am]
    exact (eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx))).mpr
      (d.cross trivial trivial sz sw sp)
  · rw [map_div₀,map_add,map_mul,map_ofNat,map_sub,ax,aq,ay,ar,an]
    exact (eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx))).mpr e

theorem pairWindow.inputSlopes {q u v z : G} {t : Fin 3 → G} {X : G → F} {R : ℝ}
    (h : pairWindow q t (fun x => τ (X x)) R u v) (hz : z = u ∨ z = v)
    (z0 : z ≠ 0) (q0 : q ≠ 0) (hp : z+q ≠ 0) (hn : z+ -q ≠ 0)
    (y r m n : F)
    (he : X z ≠ X q ∧ m = (y-r)/(2*(X z-X q)) ∧ n = (y+r)/(2*(X z-X q)))
    (hm : m^2 = X z+X q+X (z+q)) (hn' : n^2 = X z+X q+X (z+ -q)) :
    InputSlopes (τ (X z)) (τ (X q)) (τ r) R := by
  classical
  have hw := h z (by rcases hz with h'|h' <;> simp [h'])
  refine ⟨fun eq => he.1 (τ.injective eq),τ y,τ m,τ n,τ (X (z+q)),τ (X (z+ -q)),
    ?_,?_,?_,?_,?_,?_,(hw q (by simp [slopeWindow]) hp).1,(hw (-q) (by simp [slopeWindow]) hn).1⟩
  · rw [he.2.1,map_div₀,map_sub,map_mul,map_ofNat,map_sub]
  · rw [he.2.2,map_div₀,map_add,map_mul,map_ofNat,map_sub]
  · rw [← map_pow,hm,map_add,map_add]
  · rw [← map_pow,hn',map_add,map_add]
  · simpa using (hw 0 (by simp [slopeWindow]) (by simpa using z0)).1
  · simpa using (h 0 (by simp) q (by simp [slopeWindow]) (by simpa using q0)).1

#print axioms slopeSquare_descent
#print axioms slopePair_descent
#print axioms pairWindow.inputSlopes
end Q484.Height.MarkedUnit
