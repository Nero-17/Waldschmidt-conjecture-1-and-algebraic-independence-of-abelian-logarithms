import Q484.HeightFull.IntegralGridLift
import Q484.Smooth.Ideal

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.Smooth

variable {I J X Y F R : Type} [Field F] [CommRing R] [Algebra R F]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem liftEndpoint_clears (r : ℕ) (total : Matrix Y X F)
    (terms : Word I J r → Matrix Y X F) {D : Ideal R}
    (htotal : ∀ i j, IdealClears D (total i j))
    (hterms : ∀ w, w ≠ (fun _ => .scalar) → ∀ i j, IdealClears D (terms w i j))
    (w : Word I J r) (i : Y) (j : X) :
    IdealClears D (liftEndpoint r total terms w i j) := by
  let s : Word I J r := fun _ => .scalar
  by_cases hw : w = s
  · subst w
    let f := fun u : Word I J r => pureCoordinates (2*r) (direction I J F) u * terms u i j
    have hs : f s = terms s i j := by
      simp [f, s, pureCoordinates, direction, rawFrame]
    have he : directionEndpoint r terms i j =
        terms s i j + ∑ u ∈ Finset.univ.erase s, f u := by
      rw [directionEndpoint, Matrix.sum_apply]
      change (∑ u, f u) = _
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ s), hs]
    have eq : liftEndpoint r total terms s i j =
        total i j - ∑ u ∈ Finset.univ.erase s, f u := by
      rw [liftEndpoint, if_pos (show s = (fun _ => .scalar) from rfl),
        Matrix.add_apply, Matrix.sub_apply, he]
      abel
    rw [eq]
    let S : Subring F := (algebraMap R F).range
    have hd (a : Col I J) : direction I J F a ∈ S := by
      cases a <;> simp [direction, rawFrame, Matrix.one_apply] <;> split <;> simp
    have hsum : IdealClears D (∑ u ∈ Finset.univ.erase s, f u) := by
      apply IdealClears.sum
      intro u hu a ha
      obtain ⟨b, hb⟩ := hterms u (Finset.mem_erase.mp hu).1 i j a ha
      have hc : pureCoordinates (2*r) (direction I J F) u ∈ S :=
        S.prod_mem fun k _ => hd (u k)
      obtain ⟨c, hc⟩ := hc
      refine ⟨c*b, ?_⟩
      unfold f
      rw [mul_left_comm, hb, map_mul, hc]
    intro a ha
    obtain ⟨b, hb⟩ := htotal i j a ha
    obtain ⟨c, hc⟩ := hsum a ha
    exact ⟨b-c, by rw [mul_sub, hb, hc, map_sub]⟩
  · rw [liftEndpoint_other r total terms w hw]
    exact hterms w hw i j

#print axioms liftEndpoint_clears
end Q484.HeightGrid
