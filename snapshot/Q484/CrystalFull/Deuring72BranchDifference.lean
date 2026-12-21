import Q484.CrystalFull.Deuring72Torsor

namespace Q484.CrystalFull
open scoped TensorProduct
universe u

theorem deuring72_branch_difference
    {B R H : Type u} [CommRing B] [CommRing R] [CommRing H] [Algebra B R] [Algebra B H]
    {ι : Type*} (b : Module.Basis ι B R) (i : ι)
    {G D : Type u} [AddCommGroup G] [AddCommGroup D] (label : G →+ D) (d : D)
    (pt : (R →ₐ[B] R ⊗[B] R) → G) (ker : (H →ₐ[B] R ⊗[B] R) → G)
    (branch : ∀ p, label (pt p) = d)
    (zero : ∀ z, label z = 0 → ∃ h, ker h = z)
    (x : R)
    (inv : ∀ p q h, pt p + ker h = pt q → p x = q x) :
    ∃! c : B, algebraMap B R c = x := by
  let p : R →ₐ[B] R ⊗[B] R := Algebra.TensorProduct.includeLeft
  let q : R →ₐ[B] R ⊗[B] R := Algebra.TensorProduct.includeRight
  have z : label (pt q - pt p) = 0 := by rw [map_sub,branch,branch,sub_self]
  obtain ⟨h,hh⟩ := zero _ z
  exact deuring72_branch_scalar b i x (inv p q h (by rw [hh]; abel))

#print axioms deuring72_branch_difference
end Q484.CrystalFull
