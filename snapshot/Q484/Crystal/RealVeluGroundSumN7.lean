import Q484.MixedSlots.FirstVeluSumGround

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2500000

theorem firstDeuringRealVeluGroundSumN7 {F L J : Type} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] [DecidableEq L]
    {D Z : J → Type} [∀ l, AddCommGroup (D l)] [∀ l, AddCommGroup (Z l)]
    (φ : ∀ l, D l →+ Z l) [∀ l, Fintype (φ l).ker] [∀ l, DecidableEq (φ l).ker]
    (X : ∀ l, (φ l).ker → L)
    (E : J → WeierstrassCurve.Affine F) [∀ l, (E l).IsElliptic]
    (H : ∀ l, AddSubgroup (Point ((E l).baseChange L)))
    (e : ∀ l, (φ l).ker ≃+ H l)
    (coord : ∀ l (x : (φ l).ker), x ≠ 0 → X l x = affineCoords _ (e l x).val false)
    (stable : ∀ l (g : L ≃ₐ[F] L) (P : H l), g • P.val ∈ H l) :
    ∃ S : J → F, ∀ l, (∑ x ∈ Finset.univ.erase (0 : (φ l).ker), X l x) =
      algebraMap F L (S l) := by
  classical
  refine Classical.axiomOfChoice (α := J) (β := fun _ => F)
    (r := fun l s => (∑ x ∈ Finset.univ.erase (0 : (φ l).ker), X l x) =
      algebraMap F L s) ?_
  intro l
  letI : Fintype (H l) := Fintype.ofEquiv _ (e l).toEquiv
  obtain ⟨s,hs⟩ := firstVeluSumGround (E l) (H l) (stable l)
  refine ⟨s,?_⟩
  rw [hs]
  refine Finset.sum_bij (fun x _ => e l x) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1
      ((e l).injective (h.trans (map_zero (e l)).symm)), Finset.mem_univ _⟩
  · intro x _ y _ h
    exact (e l).injective h
  · intro y hy
    obtain ⟨x,rfl⟩ := (e l).surjective y
    refine ⟨x,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩
    intro h
    exact (Finset.mem_erase.mp hy).1 ((congrArg (e l) h).trans (map_zero (e l)))
  · intro x hx
    exact coord l x (Finset.mem_erase.mp hx).1

#print axioms firstDeuringRealVeluGroundSumN7
end Q484.Crystal.NeroFirstCopy
