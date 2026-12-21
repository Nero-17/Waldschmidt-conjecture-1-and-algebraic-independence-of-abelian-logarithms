import Q484.Crystal.RealVeluWidePeriod23
import Q484.MixedSlots.ThreeShiftPeriods

namespace Q484.Crystal.NeroFirstCopy
open Q484.Crystal Q484.JointCrystal Q484.MixedSlots

theorem firstDeuringRealVeluWideExp23 {K L D : Type} [Field K] [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [AddCommGroup D]
    {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (s i : Fin 3) {G : Type} [AddCommGroup G]
    (exp : ℂ →+ G) (ker : ∀ z, exp z = 0 ↔ z ∈ (threeShiftPair d hi s).lattice)
    (ι : D →+ G) (H : AddSubgroup D)
    (a b : ℤ × ℤ)
    (ha : (d i).Λ a = (d s).Λ (1,0)) (hb : (d i).Λ b = (d s).Λ (0,1))
    (lift : ∀ h : H, ∃ p : ℤ × ℤ, exp ((d i).Λ p) = ι h.val)
    (x : exp ((d i).Λ (1,0)) ∈ H.map ι)
    (y : exp ((d i).Λ (0,1)) ∈ H.map ι) :
    (∀ z, (d i).exp z = 0 ↔ z ∈ (threeShiftPair d hi i).lattice) ∧
    (∀ z, exp z ∈ H.map ι ↔ z ∈ (threeShiftPair d hi i).lattice) := by
  have exactI (z : ℂ) : (d i).exp z = 0 ↔ z ∈ (threeShiftPair d hi i).lattice := by
    change (d i).exp z = 0 ↔ z ∈ ((threeShiftPair d hi i).lattice : Set ℂ)
    rw [← threeShiftPeriods_range d hi i]
    exact (d i).exactness z
  refine ⟨exactI, firstDeuringRealVeluWidePeriod23 (threeShiftPair d hi s)
    (threeShiftPair d hi i) exp ker ι H (d i).exp exactI ?_ ?_ ?_ x y⟩
  · exact ((d i).exactness _).mpr ⟨a,ha⟩
  · exact ((d i).exactness _).mpr ⟨b,hb⟩
  · intro h
    obtain ⟨p,hp⟩ := lift h
    exact ⟨(d i).Λ p, ((d i).exactness _).mpr ⟨p,rfl⟩, hp⟩

#print axioms firstDeuringRealVeluWideExp23
end Q484.Crystal.NeroFirstCopy
