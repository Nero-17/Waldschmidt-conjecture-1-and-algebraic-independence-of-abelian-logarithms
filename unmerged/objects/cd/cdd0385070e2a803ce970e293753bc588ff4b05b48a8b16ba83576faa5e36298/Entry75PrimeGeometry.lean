import Q484.JointCrystal.Entry75Count
import Q484.Crystal.PointFrob

namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k]

theorem entry75FixedField (k : Type*) [Field k] [Fintype k] [Algebra k K]
    (x : K) (hx : x ^ Fintype.card k = x) : ∃ a : k, algebraMap k K a = x := by
  let f : K[X] := X ^ Fintype.card k - X
  have nz : f ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  let S := Finset.univ.image (algebraMap k K)
  have sub : S ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots nz, IsRoot.def]
    simp [f, ← map_pow,FiniteField.pow_card]
  have eq : S = f.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [show S.card = Fintype.card k from
      (Finset.card_image_of_injective _ (algebraMap k K).injective).trans Finset.card_univ]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' f).trans ?_)
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_X_pow,natDegree_X]
    exact max_le le_rfl Fintype.one_lt_card.le
  have mem : x ∈ S := by
    rw [eq,Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    simp [f,hx]
  obtain ⟨a,_,h⟩ := Finset.mem_image.mp mem
  exact ⟨a,h⟩

noncomputable def entry75Incl (K : Type*) [Field K] [Algebra k K] (E : Affine k) :
    E.Point → (E.baseChange K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((E.map_nonsingular (algebraMap k K).injective x y).mpr h)

theorem entry75Incl_inj (K : Type*) [Field K] [Algebra k K] (E : Affine k) :
    Function.Injective (entry75Incl K E) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,g⟩) he
  · rfl
  · cases he
  · cases he
  · simp only [entry75Incl,Point.some.injEq] at he
    exact Point.some.injEq _ _ _ _ _ _ |>.mpr
      ⟨(algebraMap k K).injective he.1,(algebraMap k K).injective he.2⟩

end Q484.JointCrystal
