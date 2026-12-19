import Q484.HeightFull.N7LocalOriginGenerator

namespace Q484.HeightFull

theorem n7OriginChart23 {B C F : Type} [CommRing B] [CommRing C] [Field F]
    (r : B →+* C) (j : C →+* F) (s : F)
    (hj : Function.Injective j) (hr : Function.Injective r)
    (coord : ∃ u, j (r u) = s)
    (hs : s ≠ 0) (inv : ∃ y, j y = s⁻¹)
    (clear : ∀ x : C, ∃ n : ℕ, ∃ b : B, j x * s ^ n = j (r b)) :
    ∃ (_ : Algebra B C) (u : B), IsLocalization.Away u C ∧
      (∀ f, algebraMap B C f = r f) ∧ j (r u) = s := by
  obtain ⟨u,hu⟩ := coord
  obtain ⟨y,hy⟩ := inv
  letI : Algebra B C := r.toAlgebra
  have unit : IsUnit (r u) := by
    have hy' : r u * y = 1 := by
      apply hj
      rw [map_mul,hu,hy,mul_inv_cancel₀ hs,map_one]
    exact ⟨⟨r u,y,hy', (mul_comm _ _).trans hy'⟩,rfl⟩
  refine ⟨inferInstance,u,?_,fun _ => rfl,hu⟩
  change IsLocalization (Submonoid.powers u) C
  constructor
  constructor
  · intro z
    obtain ⟨n,hn⟩ := z.property
    change IsUnit (r z.val)
    rw [← hn,map_pow]
    exact unit.pow n
  · intro x
    obtain ⟨n,b,hb⟩ := clear x
    refine ⟨(b,⟨u ^ n,n,rfl⟩),?_⟩
    change x * r (u ^ n) = r b
    apply hj
    rw [map_mul,map_pow,map_pow,hu,hb]
  · intro a b hab
    have eq : a = b := hr hab
    exact ⟨1,by rw [eq]⟩

end Q484.HeightFull
