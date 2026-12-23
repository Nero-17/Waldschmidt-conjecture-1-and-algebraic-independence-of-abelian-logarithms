import U30_triangle
import U30_marginal
import Q484.Perimeter.Hull
import Q484.Perimeter.Segment
import Q484.Perimeter.ScalarMonotone

namespace Q484.Perimeter.Scalar
open Q484.Spectral (cartesianLength)
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
include diag pos pair

theorem u30_segment {s : Set (ℝ × ℝ)} {a b x} (hs : s.Finite)
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ segment ℝ a b) :
    Δ (insert x s) = Δ s := by
  by_cases hin : x ∈ s
  · rw [Set.insert_eq_of_mem hin]
  have hax : a ≠ x := fun e => hin (e ▸ ha)
  have hbx : b ≠ x := fun e => hin (e ▸ hb)
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨r,q,_,_,he,rfl⟩ := hx
    exact hax (by rw [← add_smul, he, one_smul])
  have hp := pos {a,b,x} (by simp) ⟨a,by simp,b,by simp,hab⟩
  have tri := Digits1513.u30_triangle G diag hab hax hbx hp
  rw [pair a b, pair a x, pair b x] at tri
  apply le_antisymm _ (price_mono G diag pos (hs.insert x) ⟨a,ha⟩ (Set.subset_insert x s))
  linarith only [tri, cartesianLength_segment hx, u30_marginal G diag pos pair hs ha hb hab hin]

theorem u30_hull {s t : Set (ℝ × ℝ)} (hs : s.Finite) (ht : t.Finite)
    (he : convexHull ℝ s = convexHull ℝ t) : Δ s = Δ t := by
  have aux (u v : Set (ℝ × ℝ)) (hu : u.Finite) (hv : v.Finite)
      (e : convexHull ℝ u = convexHull ℝ v) : Δ u ≤ Δ v := by
    rcases u.eq_empty_or_nonempty with rfl | nu
    · have hv0 : v = ∅ := by
        apply Set.eq_empty_of_subset_empty
        have h := subset_convexHull ℝ v
        rw [← e, convexHull_empty] at h
        exact h
      rw [hv0]
    have nv : v.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at e
      obtain ⟨a,ha⟩ := nu
      have hmem := subset_convexHull ℝ u ha
      rw [e] at hmem
      exact hmem
    let D := fun w : Set (ℝ × ℝ) => Δ (w ∪ v)
    have hd : D u = D v := by
      refine hull_invariant D ?_ ?_ hu hv e
      · intro l r _ hr hlr
        exact price_mono G diag pos (hr.union hv) (nv.mono Set.subset_union_right)
          (Set.union_subset_union hlr (Set.Subset.refl v))
      · intro w a b x hw ha hb hx
        unfold D
        rw [Set.insert_union]
        exact u30_segment G diag pos pair (hw.union hv) (Or.inl ha) (Or.inl hb) hx
    simpa [D] using (price_mono G diag pos (hu.union hv) nu Set.subset_union_left).trans hd.le
  exact le_antisymm (aux s t hs ht he) (aux t s ht hs he.symm)

end Q484.Perimeter.Scalar
