import Q484.HeightFull.VectorPairScale

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}

theorem vectorArchSurj (E : VectorExtension A) (deg : E.degree = 1)
    (c : Fin E.degree → K) (hc : c ≠ 0)
    (l : ℂ →+ A.pointsOver ℂ) {periods : ℤ × ℤ →+ ℂ}
    (exactness : ∀ z, l z = 0 ↔ ∃ v, periods v = z)
    (surj : Function.Surjective l)
    (b : A.pointsOver ℂ → E.ambientPoints ℂ) (ζ : ℂ → ℂ)
    (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ)
    (proj : ∀ z w, E.project _ (expV (z,w)) = l z)
    (ch : ∀ z w, l z ≠ 0 → expV (z,w + ζ z) = b (l z) + vectorPairMap E (algebraMap K ℂ) c w) :
    Function.Surjective expV := by
  have ex : ∃ a : ℂ, a ∉ Set.range periods := by
    by_contra! h
    have eq : Set.range periods = Set.univ := Set.eq_univ_of_forall h
    exact Set.not_countable_univ (α := ℂ) (eq ▸ Set.countable_range periods)
  obtain ⟨a,ha⟩ := ex
  have hn : l a ≠ 0 := fun h => ha ((exactness a).mp h)
  have vert (w : ℂ) : expV (0,w) = vectorPairMap E (algebraMap K ℂ) c w := by
    have eq : ((0,w) : ℂ × ℂ) = (a,w + ζ a) - (a,0 + ζ a) := by
      ext <;> simp
    rw [eq,map_sub,ch a w hn,ch a 0 hn,map_zero,add_zero,add_sub_cancel_left]
  intro x
  obtain ⟨z,hz⟩ := surj (E.project _ x)
  obtain ⟨w,hw⟩ := (vectorPairScale E (algebraMap K ℂ) c deg hc).2.2.1
    (x - expV (z,0)) (by rw [map_sub,proj,hz,sub_self])
  exact ⟨(0,w) + (z,0),by rw [map_add,vert,hw,sub_add_cancel]⟩

#print axioms vectorArchSurj
end Q484.HeightFull

