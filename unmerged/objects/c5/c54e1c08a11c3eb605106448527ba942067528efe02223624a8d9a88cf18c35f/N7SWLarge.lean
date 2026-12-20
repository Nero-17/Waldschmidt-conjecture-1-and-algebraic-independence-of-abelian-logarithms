import Q484.HeightFull.N7SWScale
import Q484.HeightFull.N7BasisPRVector
namespace Q484.HeightFull

theorem n7SWScaleAt {p : ℕ} [Fact p.Prime]
    {F T : Type} [Field F] [CharZero F] [Field T] [CharZero T] [Algebra F T]
    (incl : ℚ_[p] →ₐ[ℚ] T) (r : Bool → ℚ_[p])
    (hr : AlgebraicIndependent F (incl ∘ r))
    (d m : F) (hd : d ≠ 0) (hm : m ≠ 0) (n : ℕ)
    (x : Bool → T)
    (hx : ∀ i, x i = algebraMap F T ((-2 / d)^n / m^2) * incl (r i)) :
    AlgebraicIndependent F x := by
  rw [funext hx]
  exact n7SWScale d m hd hm n (incl ∘ r) hr

theorem n7SWRatioLarge {p : ℕ} [Fact p.Prime]
    {F T : Type} [Field F] [Field T] [CharZero T] [Algebra F T]
    (incl : ℚ_[p] →ₐ[ℚ] T) {r : Bool → ℚ_[p]}
    {d m x y : T} {n : ℕ}
    (hd : d ≠ 0) (hm : m ≠ 0)
    (coords : x = ((-2/d)^n / m^2) * incl (r false) ∧
      y = ((-2/d)^n / m^2) * incl (r true))
    (ht : Transcendental F (incl (r false / r true))) :
    Transcendental F (x / y) := by
  have hc : (-2/d)^n / m^2 ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (by norm_num) hd))
      (pow_ne_zero _ hm)
  rw [coords.1, coords.2, mul_div_mul_left _ _ hc, ← map_div₀]
  exact ht

theorem n7PRSpanLarge {L W : Type} [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    {d m : L} (hd : d ≠ 0) (hm : m ≠ 0) (n : ℕ) (reg v : W)
    (hPR : reg = ((-2 / d)^n / m^2) • v) :
    Submodule.span L ({reg} : Set W) = Submodule.span L ({v} : Set W) := by
  let a : L := (-2 / d) ^ n / m ^ 2
  have ha : a ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr two_ne_zero) hd)) (pow_ne_zero _ hm)
  change reg = a • v at hPR
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    rw [hPR]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v)
  · apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hrev : a⁻¹ • reg = v := by rw [hPR, inv_smul_smul₀ ha]
    exact hrev ▸ (Submodule.smul_mem (Submodule.span L ({reg} : Set W))
      a⁻¹ (Submodule.mem_span_singleton_self reg))
#print axioms n7SWScaleAt
#print axioms n7SWRatioLarge
#print axioms n7PRSpanLarge
end Q484.HeightFull
