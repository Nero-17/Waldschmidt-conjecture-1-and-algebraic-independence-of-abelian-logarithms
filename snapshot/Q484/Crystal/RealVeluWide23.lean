import Q484.Crystal.RealVeluCoset23

namespace Q484.Crystal.NeroFirstCopy
open scoped PeriodPair

theorem firstDeuringRealVeluWide23 {D G T : Type} [AddCommGroup D]
    [AddCommGroup G] [AddCommGroup T] (L' : PeriodPair)
    (exp : ℂ →+ G) (ι : D →+ G) (H : AddSubgroup D)
    (q : G →+ T) (hq : q.ker = H.map ι)
    (exp' : ℂ →+ T) (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (comm : ∀ z, q (exp z) = exp' z) :
    ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice := by
  intro z
  rw [← hq]
  change q (exp z) = 0 ↔ _
  rw [comm, ker']

theorem firstDeuringRealVeluWideLifts23 {D G : Type} [AddCommGroup D] [AddCommGroup G]
    (L L' : PeriodPair) (exp : ℂ →+ G)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : D →+ G) (H : AddSubgroup D)
    (incl : ∀ z : ℂ, z ∈ L.lattice → z ∈ L'.lattice)
    (lift : ∀ h : H, ∃ w : ℂ, w ∈ L'.lattice ∧ exp w = ι h.val)
    (u v : ℂ) (hu : exp u ∈ H.map ι) (hv : exp v ∈ H.map ι)
    (span : ∀ w : L'.lattice, ∃ m n : ℤ, w.val = m • u + n • v) :
    ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice := by
  intro z
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨w,hw,eq⟩ := lift ⟨x,hx⟩
    have diff : z - w ∈ L.lattice := by
      apply (ker _).mp
      rw [map_sub, eq]
      exact sub_eq_zero.mpr hz.symm
    simpa only [sub_add_cancel] using L'.lattice.add_mem (incl _ diff) hw
  · intro hz
    obtain ⟨m,n,hmn⟩ := span ⟨z,hz⟩
    change z = m • u + n • v at hmn
    rw [hmn, map_add, map_zsmul, map_zsmul]
    exact (H.map ι).add_mem ((H.map ι).zsmul_mem hu m) ((H.map ι).zsmul_mem hv n)

#print axioms firstDeuringRealVeluWide23
#print axioms firstDeuringRealVeluWideLifts23
end Q484.Crystal.NeroFirstCopy
