import Q484.Crystal.RealVeluWide23

namespace Q484.Crystal.NeroFirstCopy
open scoped PeriodPair

theorem firstDeuringRealVeluSpan23 (L : PeriodPair) (w : L.lattice) :
    ∃ m n : ℤ, w.val = m • L.ω₁ + n • L.ω₂ := by
  obtain ⟨m,n,h⟩ := L.mem_lattice.mp w.property
  exact ⟨m,n,by simpa only [zsmul_eq_mul] using h.symm⟩

theorem firstDeuringRealVeluWidePeriod23 {D G T : Type} [AddCommGroup D]
    [AddCommGroup G] [AddCommGroup T] (L L' : PeriodPair)
    (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : D →+ G) (H : AddSubgroup D)
    (exp' : ℂ →+ T) (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (old₁ : exp' L.ω₁ = 0) (old₂ : exp' L.ω₂ = 0)
    (lift : ∀ h : H, ∃ w : ℂ, exp' w = 0 ∧ exp w = ι h.val)
    (new₁ : exp L'.ω₁ ∈ H.map ι) (new₂ : exp L'.ω₂ ∈ H.map ι) :
    ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice := by
  refine firstDeuringRealVeluWideLifts23 L L' exp ker ι H ?_ ?_
    L'.ω₁ L'.ω₂ new₁ new₂ (firstDeuringRealVeluSpan23 L')
  · intro z hz
    obtain ⟨m,n,h⟩ := firstDeuringRealVeluSpan23 L ⟨z,hz⟩
    change z = m • L.ω₁ + n • L.ω₂ at h
    apply (ker' z).mp
    rw [h, map_add, map_zsmul, map_zsmul, old₁, old₂, smul_zero, smul_zero, zero_add]
  · intro x
    obtain ⟨w,hw,hx⟩ := lift x
    exact ⟨w,(ker' w).mp hw,hx⟩

#print axioms firstDeuringRealVeluSpan23
#print axioms firstDeuringRealVeluWidePeriod23
end Q484.Crystal.NeroFirstCopy
