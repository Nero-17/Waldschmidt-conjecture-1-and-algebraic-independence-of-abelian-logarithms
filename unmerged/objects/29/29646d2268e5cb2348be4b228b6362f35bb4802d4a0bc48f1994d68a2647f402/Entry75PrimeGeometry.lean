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
  · rw [Point.some.injEq]
    exact ⟨(algebraMap k K).injective (congrArg (fun p => affineCoords (E.baseChange K).toAffine p false) he),
      (algebraMap k K).injective (congrArg (fun p => affineCoords (E.baseChange K).toAffine p true) he)⟩

variable (p r : ℕ) [Fact p.Prime] [CharP K p] (E : Affine k)
    (card : Fintype.card k = p ^ r)

theorem entry75FixedPoint (P : (E.baseChange K).toAffine.Point) :
    pointFrob p r E (residuePower_fixed_of_card (K:=K) p r card) P = P ↔
      P ∈ Set.range (entry75Incl K E) := by
  constructor
  · intro h
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y g =>
      have hx : x ^ (p^r) = x := congrArg (fun q => affineCoords (E.baseChange K).toAffine q false) h
      have hy : y ^ (p^r) = y := congrArg (fun q => affineCoords (E.baseChange K).toAffine q true) h
      obtain ⟨a,rfl⟩ := entry75FixedField k x (by rw [card,hx])
      obtain ⟨b,rfl⟩ := entry75FixedField k y (by rw [card,hy])
      exact ⟨.some a b ((E.map_nonsingular (algebraMap k K).injective a b).mp g),rfl⟩
  · rintro ⟨(_ | ⟨a,b,g⟩),rfl⟩
    · rfl
    · apply affineCoords_inj (E.baseChange K).toAffine (by intro h; cases h) (by intro h; cases h)
      funext l
      cases l
      · exact residuePower_fixed_of_card (K:=K) p r card a
      · exact residuePower_fixed_of_card (K:=K) p r card b

def entry75FixedKernel {P : Type*} [AddCommGroup P] (f : AddMonoid.End P) :=
  (AddMonoidHom.id P - (show P →+ P from f)).ker

theorem entry75PrimeGeometry (K : Type*) [Field K] [Algebra k K] [CharP K p] [E.IsElliptic] :
    Nat.card (entry75FixedKernel (pointFrob p r E (residuePower_fixed_of_card (K:=K) p r card))) = Nat.card E.Point :=
  entry75KernelCount (pointFrob p r E (residuePower_fixed_of_card (K:=K) p r card)) (entry75Incl K E) (entry75Incl_inj K E) (entry75FixedPoint p r E card)

#print axioms entry75PrimeGeometry
end Q484.JointCrystal
