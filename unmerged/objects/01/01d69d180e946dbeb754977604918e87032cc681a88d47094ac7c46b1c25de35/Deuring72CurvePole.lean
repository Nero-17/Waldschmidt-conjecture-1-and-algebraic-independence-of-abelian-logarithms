import Q484.CrystalFull.Deuring72Pole
import Q484.CrystalFull.Deuring72PoleElement
import Q484.CrystalFull.Deuring72Tate

namespace Q484.CrystalFull
open Q484.Crystal Cardinal

theorem deuring72_curve_pole (p : ℕ) [Fact p.Prime]
    {k K L : Type} [Field k] [Field K] [NontriviallyNormedField L] [IsAlgClosed L]
    [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] [Algebra k K] [Algebra k L]
    (hK : Algebra.trdeg k K ≤ 1) (j : K) (hj : Transcendental k j) :
    ∃ f : K →ₐ[k] L, 1 < ‖f j‖ := by
  let U := IntermediateField.adjoin k ({j} : Set K)
  have hp : Algebra.trdeg k U ≠ 0 := by
    intro h
    letI : Algebra.IsAlgebraic k U := trdeg_eq_zero_iff.mp h
    let x : U := ⟨j, IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
    exact hj ((Algebra.IsAlgebraic.isAlgebraic (R := k) x).algHom U.val)
  have hd : Algebra.trdeg U K = 0 := by
    by_contra h
    rw [← trdeg_add_eq k U (A := K)] at hK
    have htwo : (1 : Cardinal.{0}) + 1 ≤ 1 :=
      (add_le_add (Cardinal.one_le_iff_ne_zero.mpr hp)
        (Cardinal.one_le_iff_ne_zero.mpr h)).trans hK
    norm_num at htwo
  obtain ⟨t,ht,hlarge⟩ := deuring72_pole_element (k := k) (L := L) p
  obtain ⟨f, hf⟩ := deuring72_pole_embedding j t hj ht (trdeg_eq_zero_iff.mp hd)
  exact ⟨f, by rw [hf]; exact hlarge⟩

#print axioms deuring72_curve_pole
end Q484.CrystalFull
