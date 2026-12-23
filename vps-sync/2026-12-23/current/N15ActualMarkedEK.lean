import Q484.QuantFull.MixedMeasureDescent
import Q484Recovery136Cond
import Q484Recovery137Cond
import Q484Recovery138Cond

namespace Q484.N15
open MvPolynomial Q484.Geometry Q484.Quant
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3000000

/-- Evaluate the cleared polynomial at the mark already chosen by the mixed rows. -/
theorem n15ActualMarkedEK {F I T L : Type} [Field F] [NontriviallyNormedField L]
    {A : AbelianVariety F} {E : VectorExtension A}
    (l : E.points →+ (I → L)) (g : Fˣ →* Multiplicative L)
    {R : E.points} {a : T → Fˣ} {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    {M : E.points × Additive (T → Fˣ)}
    (hM : M.1 = (e*k) • R)
    (hnear : ∀ i, g (M.2.toMul i) = (g (a i)) ^ (e*k))
    {r : ℕ} (f : MvPolynomial (I ⊕ T) ℤ) (hf : f ≠ 0) (hr : f.totalDegree ≤ r)
    {H D : ℝ} (hH : 2 ≤ H) (hcoeff : ∀ m, |(f.coeff m : ℝ)| ≤ H) (hD : 0 < D) :
    let c := e*k
    let z := Sum.elim (l R) (fun i => (g (a i)).toAdd)
    let marked := Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)
    let p := clearMarked c r f
    0 < c ∧ marked = (fun i => (c : L) * z i) ∧
    p.support = f.support ∧ p ≠ 0 ∧ p.totalDegree = f.totalDegree ∧ p.totalDegree ≤ r ∧
    eval marked (MvPolynomial.map (algebraMap ℤ L) p) =
      (c : L)^r * eval z (MvPolynomial.map (algebraMap ℤ L) f) ∧
    (∀ m, |(p.coeff m : ℝ)| ≤ (c : ℝ)^r * H) ∧
    Real.log ((c : ℝ)^r * H) ^ D ≤
      (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D := by
  intro c z marked p
  have hc : 0 < c := Nat.mul_pos he hk
  have scale : marked = (fun i => (c : L) * z i) := by
    funext j
    unfold marked z c
    rcases j with j | j
    · simp [hM, nsmul_eq_mul]
    · rw [Sum.elim_inr, Sum.elim_inr, hnear j]
      exact nsmul_eq_mul (e*k) (g (a j)).toAdd
  obtain ⟨hs,hn,hd,hle⟩ := clearMarked_preserves hc f hf hr
  have weight (m : (I ⊕ T) →₀ ℕ) :
      p.coeff m = f.coeff m * (c : ℤ) ^ (r - ∑ i ∈ m.support, m i) :=
    clearMarked_coeff c r f m
  refine ⟨hc,scale,hs,hn,hd,hle,?_,recovery138_height f p hc hH hD hcoeff weight⟩
  have eq : p = n15ClearScale f r (c : ℤ) := rfl
  rw [scale,eq]
  simpa only [map_natCast] using
    n15_clear_scale_eval (algebraMap ℤ L) f r (c : ℤ) z hr

#print axioms n15ActualMarkedEK
end Q484.N15
