import Q484.Signed.Matrix
import Q484.SignedOrders.Irreducible

namespace Q484.Signed
set_option maxHeartbeats 1500000

variable {L W : Type*} [Field L] [AddCommGroup W] [Module L W]

private theorem u16SplitCyclic (φ : W →ₗ[L] W) (ω : W) (r s : L) (hne : r ≠ s)
    (h : φ (φ ω) = (r+s) • φ ω - (r*s) • ω) :
    ∃ x y : W, ω = x + y ∧ φ x = r • x ∧ φ y = s • y := by
  let x := (r-s)⁻¹ • (φ ω - s • ω)
  have hx : φ x = r • x := by
    unfold x
    rw [map_smul, map_sub, map_smul, h]
    module
  have hproj : (r-s) • x = φ ω - s • ω := by
    unfold x
    rw [smul_inv_smul₀ (sub_ne_zero.mpr hne)]
  have hω : φ ω = (r-s) • x + s • ω := by rw [hproj, sub_add_cancel]
  refine ⟨x, ω - x, ?_, hx, ?_⟩
  · abel
  · rw [map_sub, hx, hω]
    module

private theorem u16DistinctRoots [CharZero L] (p : ℕ) [Fact p.Prime] (a : ℤ)
    (ha : (p : ℤ) ∣ a) (ι : ℚ_[p] →+* L) (α β : L)
    (hs : α + β = (a : L)) (hm : α * β = (p : L)) : α ≠ β := by
  intro e
  subst β
  apply signed_no_padic_root p a ha ((a : ℚ_[p]) / 2)
  apply ι.injective
  simp only [map_add, map_sub, map_mul, map_pow, map_div₀, map_ofNat,
    map_intCast, map_natCast, map_zero]
  rw [← hs, ← hm]
  ring

/-- The cyclic relation comes from the original action on both vectors.
The projections and the signed rows use that very same endomorphism. -/
theorem u16FrobeniusEigenComponents [CharZero L]
    (p : ℕ) [hp : Fact p.Prime] (_hodd : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    (A B C D : ℚ_[p]) (ht : A + D = (a : ℚ_[p]) / p)
    (hd : A * D - B * C = 1 / (p : ℚ_[p]))
    (ι : ℚ_[p] →+* L) (φ : W →ₗ[L] W) (ω η : W)
    (hω : φ ω = ι A • ω + ι B • η) (hη : φ η = ι C • ω + ι D • η)
    (α β : L) (hs : α + β = (a : L)) (hm : α * β = (p : L)) :
    α ≠ β ∧ φ (φ ω) = ((a : L) / p) • φ ω - (1 / (p : L)) • ω ∧
    ∃ x y : W, ω = x + y ∧ φ x = α⁻¹ • x ∧ φ y = β⁻¹ • y ∧
      (-(β^2) / (p : L)^2) • x + (-(α^2) / (p : L)^2) • y = -φ (φ ω) ∧
      (β^3 / (p : L)^2) • x + (α^3 / (p : L)^2) • y = (p : L) • φ (φ (φ ω)) := by
  have pn : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have ne := u16DistinctRoots p a ha ι α β hs hm
  have tr : ι A + ι D = (a : L) / p := by
    simpa only [map_add, map_div₀, map_intCast, map_natCast] using congrArg ι ht
  have det : ι A * ι D - ι B * ι C = 1 / (p : L) := by
    simpa only [map_sub, map_mul, map_div₀, map_one, map_natCast] using congrArg ι hd
  have cyclic : φ (φ ω) = ((a : L) / p) • φ ω - (1 / (p : L)) • ω := by
    rw [← tr, ← det, hω, map_add, map_smul, map_smul, hω, hη]
    module
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp (hm.trans_ne pn)
  have sum : α⁻¹ + β⁻¹ = (a : L) / p := by
    rw [← hs, ← hm]
    field_simp <;> ring
  have prod : α⁻¹ * β⁻¹ = 1 / (p : L) := by
    rw [← hm, one_div, mul_inv]
  refine ⟨ne, cyclic, ?_⟩
  rw [← sum, ← prod] at cyclic
  obtain ⟨x,y,eq,hx,hy⟩ := u16SplitCyclic φ ω α⁻¹ β⁻¹ (fun h => ne (inv_injective h)) cyclic
  obtain ⟨c₁,c₂,c₃,c₄⟩ := signedRootRows (p : L) α β pn hm
  refine ⟨x,y,eq,hx,hy,?_,?_⟩
  · rw [c₁,c₂,eq]
    simp only [map_add, map_smul, hx, hy]
    module
  · rw [c₃,c₄,eq]
    simp only [map_add, map_smul, hx, hy]
    module

#print axioms u16FrobeniusEigenComponents
end Q484.Signed
