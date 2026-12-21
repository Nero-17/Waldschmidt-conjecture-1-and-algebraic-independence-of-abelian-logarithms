import Q484.Crystal.RealVeluUniqueLift23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve.Affine

theorem firstDeuringRealVeluKernelSum23
    {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k) [D.IsElliptic]
    {G C : Type} [AddCommGroup G] [AddCommGroup C]
    (r : G →+ D.toAffine.Point) (H : AddSubgroup G) [Fintype H] [DecidableEq H]
    (φ : D.toAffine.Point →+ C) [Fintype φ.ker] [DecidableEq φ.ker]
    (f : H ≃+ φ.ker) (hf : ∀ x, (f x).val = r x.val) :
    (∑ x ∈ Finset.univ.erase (0 : H), affineCoords D.toAffine (r x.val) false) =
      ∑ y ∈ Finset.univ.erase (0 : φ.ker), affineCoords D.toAffine y.val false := by
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    exact (Finset.mem_erase.mp hx).1 (f.injective (h.trans (map_zero f).symm))
  · intro x _ y _ h
    exact f.injective h
  · intro y hy
    obtain ⟨x, rfl⟩ := f.surjective y
    refine ⟨x, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro h
    exact (Finset.mem_erase.mp hy).1 ((congrArg f h).trans (map_zero f))
  · intro x _
    rw [hf x]

#print axioms firstDeuringRealVeluKernelSum23
end Q484.Crystal.NeroFirstCopy
