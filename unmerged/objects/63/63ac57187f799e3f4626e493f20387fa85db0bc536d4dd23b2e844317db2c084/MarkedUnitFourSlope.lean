import Q484.HeightFull.MarkedUnitAtlas

namespace Q484.Height.MarkedUnit
variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
    (Z : G → F) (m : G → G → F) (u v q d : G)
    (h : ∀ x y, m x y = Z (x+y) - Z x - Z y)

include h in
theorem fourSlope :
    Z u + Z v + Z q - Z (u+v+q) =
    m d (q-d) - m u d - m v (q-d) - m (u+d) (v+q-d) := by
  rw [h,h,h,h,show d+(q-d) = q by abel,show v+(q-d) = v+q-d by abel,
    show u+d+(v+q-d) = u+v+q by abel]
  abel

section
variable {L : Type} [NormedField L] (X : G → L) (M : G → G → L) (R : ℝ)

def SlopeControl (x y : G) : Prop :=
  M x y ^ 2 = X x + X y + X (x+y) ∧ ‖X x‖ ≤ R ∧ ‖X y‖ ≤ R ∧ ‖X (x+y)‖ ≤ R

theorem SlopeControl.bound {x y : G} (a : SlopeControl X M R x y) :
    ‖M x y‖ ≤ Real.sqrt (3*R) := by
  rw [← Real.sqrt_sq (norm_nonneg (M x y))]
  apply Real.sqrt_le_sqrt
  rw [← norm_pow,a.1]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add a.2.1 a.2.2.1)) a.2.2.2).trans (by linarith))

theorem SlopeControl.ultra [IsUltrametricDist L] {x y : G} (a : SlopeControl X M R x y) :
    ‖M x y‖ ≤ Real.sqrt R := by
  rw [← Real.sqrt_sq (norm_nonneg (M x y))]
  apply Real.sqrt_le_sqrt
  rw [← norm_pow,a.1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2.1 a.2.2.1)) a.2.2.2)

variable (z : G → L) (hm : ∀ x y, M x y = z (x+y) - z x - z y)
    (a : SlopeControl X M R d (q-d)) (b : SlopeControl X M R u d)
    (c : SlopeControl X M R v (q-d)) (e : SlopeControl X M R (u+d) (v+q-d))

include hm a b c e in
theorem fourSlopeBound :
    ‖z u + z v + z q - z (u+v+q)‖ ≤ 4 * Real.sqrt (3*R) := by
  rw [fourSlope z M u v q d hm]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add a.bound b.bound)) c.bound))
    e.bound).trans ?_)
  linarith

include hm a b c e in
theorem fourSlopeUltra [IsUltrametricDist L] :
    ‖z u + z v + z q - z (u+v+q)‖ ≤ Real.sqrt R := by
  have sub (x y : L) (hx : ‖x‖ ≤ Real.sqrt R) (hy : ‖y‖ ≤ Real.sqrt R) :
      ‖x-y‖ ≤ Real.sqrt R := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  rw [fourSlope z M u v q d hm]
  exact sub _ _ (sub _ _ (sub _ _ a.ultra b.ultra) c.ultra) e.ultra
end
#print axioms fourSlope
#print axioms fourSlopeBound
#print axioms fourSlopeUltra
end Q484.Height.MarkedUnit
