import Q484.HeightFull.ActionPolarParam
import Q484.HeightFull.ActualPolarLawUnits
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem actualPolarLawNeighborhood {T P : Scheme.{0}} (p : P ⟶ T)
    (A B s w t v : Γ(T,⊤))
    (hs : p.appTop s = 0) (hw : p.appTop w = 0)
    (ht : p.appTop t = 0) (hv : p.appTop v = 0) :
    let d := 1-A*s*(v+w)-B*(v^2+v*w+w^2)
    let n := t^2+t*s+s^2+A*v^2
    let H := d * ((d^3+A*n^2*d+B*n^3) * (d^2-B*(w*d-n*s)^2))
    let D := T.basicOpen H
    (∃ x : P ⟶ D.toScheme, x ≫ D.ι = p) ∧ IsUnit (D.ι.appTop H) := by
  intro d n H D
  have hp : p.appTop H = 1 := by
    simp only [H,d,n,map_mul,map_pow,map_sub,map_add,map_one]
    exact (actualPolarLawUnits (p.appTop A) (p.appTop B) (p.appTop s)
      (p.appTop w) (p.appTop t) (p.appTop v)).1 hs hw ht hv
  constructor
  · have hr : Set.range p ⊆ Set.range D.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      change x ∈ p ⁻¹ᵁ (T.basicOpen H)
      erw [Scheme.preimage_basicOpen_top p H,hp]
      apply (P.mem_basicOpen 1 x (show x ∈ (⊤ : P.Opens) from Set.mem_univ _)).mpr
      rw [map_one]
      exact isUnit_one
    exact ⟨IsOpenImmersion.lift D.ι _ hr,IsOpenImmersion.lift_fac _ _ _⟩
  · apply D.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ (D.ι.appTop H)
    intro x hx
    apply (D.toScheme.mem_basicOpen (D.ι.appTop H) x hx).mp
    erw [← Scheme.preimage_basicOpen_top D.ι H]
    exact x.property

#print axioms actualPolarLawNeighborhood
end Q484.HeightFull
