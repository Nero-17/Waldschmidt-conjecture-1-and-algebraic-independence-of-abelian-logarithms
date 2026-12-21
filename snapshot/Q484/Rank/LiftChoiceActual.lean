import Q484.Rank.ExtensionAnyLift
import Q484.Rank.AffineUnique
import Q484.Rank.ExtensionRelations
import Q484.Rank.ExtensionPullback
import Q484.Rank.ComponentVariety
import Q484.Rank.KernelLog

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d d' n : ℕ} {A B : AbelianVariety K}

set_option maxHeartbeats 1600000 in
theorem extension_lift_choice_actual (main : allPlacesUniversalLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (E : VectorExtension B) (G : VectorExtension A) (hE : E.universal)
    (f : B.variety ⟶ A.variety) [IsMonHom f] [IsClosedImmersion f.left]
    (C : E.parameters (Fin d)) (hc : E.goodParameters C)
    (D : G.parameters (Fin n)) (hg : G.goodParameters D)
    (log : G.points →+ (Fin n → L)) (hl : G.normalizedLog p D log)
    (R : G.points) (hr : (B.trivialExtension.pointMap A.trivialExtension f).range =
      componentIn (pointClosure (AddSubgroup.zmultiples (G.project (fieldSource K) R))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety)) 
    (j : E.total ⟶ G.total) [IsMonHom j] (hcomm : j ≫ G.projection = E.projection ≫ f)
    (a : ℕ) (ha : 0 < a) (Q : E.points)
    (hf : B.trivialExtension.pointMap A.trivialExtension f (E.project (fieldSource K) Q) =
      a • G.project (fieldSource K) R) 
    (C' : E.parameters (Fin d')) (hc' : E.goodParameters C')
    (j' : E.total ⟶ G.total) [IsMonHom j'] (hcomm' : j' ≫ G.projection = E.projection ≫ f)
    (a' : ℕ) (ha' : 0 < a') (Q' : E.points)
    (hf' : B.trivialExtension.pointMap A.trivialExtension f (E.project (fieldSource K) Q') =
      a' • G.project (fieldSource K) R) :
    ∃ c c' : Fin n → K,
      log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c ∧
      log (a' • R - E.pointMap G j' Q') = algebraMap K L ∘ c' ∧
      let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
      let M' := E.coordinateMatrix C' hc' (D.pull j' (MonObj.one_comp (X := fieldSource K) j'))
      let b := fun i => (a : K)⁻¹ * c i
      let b' := fun i => (a' : K)⁻¹ * c' i
      Set.range (fun x => b + M *ᵥ x) = Set.range (fun x => b' + M' *ᵥ x) ∧
      (∃ x, M *ᵥ x = b' - b) ∧ M.rank = M'.rank := by
  obtain ⟨c, _, he, hi, ht⟩ := extension_any_lift main p hd E G hE f C hc D hg
    log hl R hr j hcomm a ha Q hf
  obtain ⟨c', _, he', hi', ht'⟩ := extension_any_lift main p hd E G hE f C' hc' D hg
    log hl R hr j' hcomm' a' ha' Q' hf'
  refine ⟨c, c', he, he', ?_⟩
  let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
  let M' := E.coordinateMatrix C' hc' (D.pull j' (MonObj.one_comp (X := fieldSource K) j'))
  let b := fun i => (a : K)⁻¹ * c i
  let b' := fun i => (a' : K)⁻¹ * c' i
  have hs := affine_unique M M' b b' (log R) hi hi'
  refine ⟨hs, ?_, ?_⟩
  · have hm : b' ∈ Set.range (fun x => b + M *ᵥ x) := by
      rw [hs]
      exact ⟨0, by simp⟩
    obtain ⟨x, hx⟩ := hm
    change b + M *ᵥ x = b' at hx
    exact ⟨x, eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hx)⟩
  · exact_mod_cast ht.symm.trans ht'

end
end Q484.Rank
