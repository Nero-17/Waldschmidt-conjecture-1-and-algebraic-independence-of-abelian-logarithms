import Q484.Rank.ComponentDense
import Q484.Rank.TupleAllPlaces
import Q484.Rank.TupleMono

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

/-- The same connected cyclic closure and tangent inclusion work at all places. -/
theorem tuple_component_minimal_all_places (main : allPlacesAbelianLogarithm)
    {K J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] (A : AbelianVariety K) (x : J → A.points) {n : ℕ}
    (D : A.parameters (Fin n)) (hg : A.goodParameters D) :
    ∃ (F : FamilyGeometry A x) (a : ℕ) (z : F.B.points), 0 < a ∧
      F.B.trivialExtension.pointMap F.P.trivialExtension F.f z = a • F.point ∧
      F.B.cyclicDense z ∧
      (∀ (H : AddSubgroup F.P.points), IsClosed (H : Set F.P.points) →
        ∀ m : ℕ, 0 < m → m • F.point ∈ H →
          (F.B.trivialExtension.pointMap F.P.trivialExtension F.f).range ≤ H) ∧ ∀ (p : ℕ) [Fact p.Prime]
      (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
      [Algebra K L] [NormedAlgebra ℚ_[p] L], Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∃ log : A.points →+ (Fin n → L), A.normalizedLog p D log ∧
      let Y := Matrix.of (fun i j => log (x j) i)
      let T := F.columns D
      let M := Matrix.of (fun ij s => T s ij)
      let y := fun ij : Fin n × J => Y ij.1 ij.2
      RingHom.ker (aeval y : MvPolynomial (Fin n × J) K →ₐ[K] L) =
        Ideal.span (affineEquation (0 : Fin n × J → K) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = F.d ∧
      structuralRank K Y = Y.rank ∧ Y.rank = matrixSpaceRank K (Submodule.span K (Set.range T)) ∧
      structuralRank ℚ Y = matrixSpaceRank K (conjugateSpan (Submodule.span K (Set.range T))) := by
  obtain ⟨F⟩ := family_geometry A x
  obtain ⟨a,z,ha,hz,hdense⟩ := component_variety_dense F.P F.B F.f F.point F.image
  refine ⟨F,a,z,ha,hz,hdense,?_,?_⟩
  · intro H hc m hm hx
    rw [F.image]
    refine (component_subset_multiple (pointTranslation_continuous F.P.variety)
      (pointNegation_continuous F.P.variety) F.point hm).trans ?_
    intro y hy
    refine closure_minimal (s := (AddSubgroup.zmultiples (m • F.point) : Set F.P.points))
      ?_ hc hy
    intro t ht
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
    exact H.zsmul_mem hx k
  intro p hp L hL hch hcomp halg hK hnorm hd
  obtain ⟨log,hl,_⟩ := main K p L hd A n D hg
  obtain ⟨u,hu,he⟩ := F.generic main p hd D hg log hl
  refine ⟨log,hl,?_⟩
  intro Y T M y
  obtain ⟨hI,hT,hr⟩ := family_conclusions Y T u hu he
  have hM : M.rank = F.d := tupleMono_rank F.B A F.P F.f F.π F.limit F.C F.good D hg
  exact ⟨hI,by rwa [hM] at hT,hr⟩

end
#print axioms tuple_component_minimal_all_places
end Q484.Rank


