import Mathlib

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F : Type*} [Field F] [CharZero F]

private theorem jetEndpointVanish (U V W : MvPowerSeries σ F)
    (hu : constantCoeff U = 0) (hv : constantCoeff V = 0) (hw : constantCoeff W = 0)
    (A B : σ → MvPowerSeries σ F)
    (du : ∀ j, pderiv j U = A j * V)
    (dv : ∀ j, pderiv j V = B j * U)
    (dw : ∀ j, pderiv j W = A j * U) : U = 0 ∧ V = 0 ∧ W = 0 := by
  classical
  have vanish (n : ℕ) (d : σ →₀ ℕ) (hd : d.degree = n) :
      coeff d U = 0 ∧ coeff d V = 0 ∧ coeff d W = 0 := by
    induction n using Nat.strong_induction_on generalizing d with
    | ind n ih =>
      by_cases h : ∀ j, d j = 0
      · have e : d = 0 := Finsupp.ext h
        rw [e, coeff_zero_eq_constantCoeff]
        exact ⟨hu,hv,hw⟩
      push Not at h
      obtain ⟨j,hj⟩ := h
      have le : Finsupp.single j 1 ≤ d := by
        intro t
        by_cases ht : t = j
        · subst t
          rw [Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne ht]
      let e := d - Finsupp.single j 1
      have he : e + Finsupp.single j 1 = d := tsub_add_cancel_of_le le
      have hn : e.degree + 1 = n := by
        rw [← hd, ← he, map_add, Finsupp.degree_single]
      have step (f g a : MvPowerSeries σ F) (df : pderiv j f = a * g)
          (hg : ∀ t : σ →₀ ℕ, t.degree < n → coeff t g = 0) : coeff d f = 0 := by
        have hz : coeff e (pderiv j f) = 0 := by
          rw [df, coeff_mul]
          apply Finset.sum_eq_zero
          intro p hp
          have eq : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hlt : p.2.degree < n := by
            rw [← eq, map_add] at hn
            omega
          rw [hg _ hlt, mul_zero]
        rw [coeff_pderiv, he, ← Nat.cast_succ] at hz
        exact (mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      exact ⟨step U V _ (du j) (fun t ht => (ih _ ht t rfl).2.1),
        step V U _ (dv j) (fun t ht => (ih _ ht t rfl).1),
        step W U _ (dw j) (fun t ht => (ih _ ht t rfl).1)⟩
  refine ⟨?_,?_,?_⟩
  · ext d
    rw [(vanish _ d rfl).1, map_zero]
  · ext d
    rw [(vanish _ d rfl).2.1, map_zero]
  · ext d
    rw [(vanish _ d rfl).2.2, map_zero]

theorem jetEndpointUnique (v w : σ → F) (c : F)
    (X Y b X' Y' b' : MvPowerSeries σ F)
    (hx : constantCoeff X = constantCoeff X') (hy : constantCoeff Y = constantCoeff Y')
    (hb : constantCoeff b = constantCoeff b')
    (dx : ∀ j, pderiv j X = Y*C (v j))
    (dy : ∀ j, pderiv j Y = (6*X^2-C c)*C (v j))
    (db : ∀ j, pderiv j b = X*C (v j)+C (w j))
    (dx' : ∀ j, pderiv j X' = Y'*C (v j))
    (dy' : ∀ j, pderiv j Y' = (6*X'^2-C c)*C (v j))
    (db' : ∀ j, pderiv j b' = X'*C (v j)+C (w j)) :
    X = X' ∧ Y = Y' ∧ b = b' := by
  obtain ⟨u,t,r⟩ := jetEndpointVanish (X-X') (Y-Y') (b-b')
    (by rw [map_sub,hx,sub_self]) (by rw [map_sub,hy,sub_self]) (by rw [map_sub,hb,sub_self])
    (fun j => C (v j)) (fun j => 6*(X+X')*C (v j))
    (fun j => by rw [map_sub,dx,dx']; ring)
    (fun j => by rw [map_sub,dy,dy']; ring)
    (fun j => by rw [map_sub,db,db']; ring)
  exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp t,sub_eq_zero.mp r⟩

end Q484.CrystalFull
