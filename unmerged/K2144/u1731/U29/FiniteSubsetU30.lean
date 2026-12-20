import Q484.Perimeter.FlatLaw
import Q484.Perimeter.Alphabet

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical

theorem ordinary_finite_subset_U30 (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary)
    (V : Set (ℝ × ℝ)) [Fintype V] (hne : V.Nonempty) :
    cost V (fun x : V => x.val)
      (fun i => i ∈ (Set.univ : Set V) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) = δ V := by
  letI : Nonempty V := hne.to_subtype
  have e : Set.range (fun x : V => x.val) = V := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property, fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  exact (ordinary_flat_law cost h V (fun x : V => x.val) Subtype.val_injective).trans
    (congrArg δ e)

end Q484.Perimeter
#print axioms Q484.Perimeter.ordinary_finite_subset_U30
