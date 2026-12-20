import Q484.CrystalFull.TransportChangeMatrix
import Q484.CrystalFull.LiftFunctionField

namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve

theorem transport_translate_matrix {R : Type*} [CommRing R] [Algebra ℚ R]
    (E : WeierstrassCurve R) [E.IsElliptic] (c : R) :
    transportVariableMatrix E (⟨1,0,0,c⟩ : VariableChange R) = 1 := by
  rw [transport_change_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

variable {k ι : Type*} [Field k] [DecidableEq k] [Infinite k] [Finite ι]
    (E : WeierstrassCurve k) [E.IsElliptic]

theorem transport_avoid_kernel (β : ι → AddMonoid.End E.toAffine.Point)
    (T : ι → Bool × Bool → MvPolynomial Bool k) (hβ : ∀ i, represents E (T i) (β i)) :
    ∃ c : k, ∀ i P, P ≠ 0 → β i P = 0 →
      affineCoords E.toAffine P true - c ≠ 0 ∧ affineCoords E.toAffine (-P) true - c ≠ 0 := by
  classical
  letI (i : ι) : Finite (β i).ker := finite_kernel_of_graph (hβ i)
  obtain ⟨c,hc⟩ := (Set.finite_range (fun x : Σ i, (β i).ker =>
    affineCoords E.toAffine x.2.val true)).exists_notMem
  refine ⟨c,fun i P _ h => ⟨sub_ne_zero.mpr ?_,sub_ne_zero.mpr ?_⟩⟩
  · exact fun e => hc ⟨⟨i,⟨P,h⟩⟩,e⟩
  · have hn : β i (-P) = 0 := by rw [map_neg,h,neg_zero]
    exact fun e => hc ⟨⟨i,⟨-P,hn⟩⟩,e⟩

theorem transport_avoid_cover (β : ι → AddMonoid.End E.toAffine.Point)
    (T : ι → Bool × Bool → MvPolynomial Bool k) (hβ : ∀ i, represents E (T i) (β i)) :
    ∃ c : k, ∀ i P, (P ≠ 0 ∧ β i P ≠ 0) ∨
      ((P = 0 ∨ (affineCoords E.toAffine P true - c ≠ 0 ∧
        affineCoords E.toAffine (-P) true - c ≠ 0)) ∧ β i P = 0) := by
  obtain ⟨c,h⟩ := transport_avoid_kernel E β T hβ
  refine ⟨c,fun i P => ?_⟩
  by_cases hp : P = 0
  · exact Or.inr ⟨Or.inl hp,by rw [hp,map_zero]⟩
  by_cases hk : β i P = 0
  · exact Or.inr ⟨Or.inr (h i P hp hk),hk⟩
  exact Or.inl ⟨hp,hk⟩

#print axioms transport_avoid_cover
#print axioms transport_translate_matrix
end Q484.Crystal
