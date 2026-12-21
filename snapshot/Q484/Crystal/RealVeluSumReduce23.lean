import Q484.Crystal.RealVeluSpecNormalizeN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve.Affine

theorem firstDeuringRealVeluSumReduce23
    {F L O k : Type} [Field F] [Field L] [Algebra F L] [CommRing O]
    [Field k] [DecidableEq k]
    (ι : O →+* L) (inj : Function.Injective ι) (red : O →+* k)
    (D : WeierstrassCurve k) [D.IsElliptic]
    {G : Type} [AddCommGroup G] (r : G →+ D.toAffine.Point)
    (H : AddSubgroup G) [Fintype H] [DecidableEq H]
    (X : H → L) (S : F)
    (sum : (∑ i ∈ Finset.univ.erase (0 : H), X i) = algebraMap F L S)
    (integral : ∀ i : H, i ≠ 0 → ∃ x : O, ι x = X i ∧
      red x = affineCoords D.toAffine (r i.val) false) :
    ∃ s : O, ι s = algebraMap F L S ∧
      red s = (∑ i ∈ Finset.univ.erase (0 : H),
        affineCoords D.toAffine (r i.val) false) ∧
      ∀ t : O, ι t = algebraMap F L S → t = s := by
  classical
  let lift : H → O := fun i => if hi : i ≠ 0 then (integral i hi).choose else 0
  have compat (i : H) (hi : i ≠ 0) :
      ι (lift i) = X i ∧ red (lift i) = affineCoords D.toAffine (r i.val) false := by
    dsimp only [lift]
    rw [dif_pos hi]
    exact (integral i hi).choose_spec
  have image : ι (∑ i ∈ Finset.univ.erase (0 : H), lift i) = algebraMap F L S := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) sum
    intro i hi
    exact (compat i (Finset.mem_erase.mp hi).1).1
  refine ⟨_, image, ?_, fun t ht => inj (ht.trans image.symm)⟩
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact (compat i (Finset.mem_erase.mp hi).1).2

#print axioms firstDeuringRealVeluSumReduce23
end Q484.Crystal.NeroFirstCopy
