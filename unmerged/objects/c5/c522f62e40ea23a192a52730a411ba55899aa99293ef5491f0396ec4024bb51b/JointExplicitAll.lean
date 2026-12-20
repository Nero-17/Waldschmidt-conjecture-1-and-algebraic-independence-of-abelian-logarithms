import Q484.Rank.JointExplicit
import Q484.Rank.JointExplicitBranch
namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Mixed MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

set_option maxHeartbeats 1800000 in
theorem arbitrary_joint_explicit_all (main : allPlacesMixedLogarithm)
    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (classification : ∀ B : AbelianVariety K, VectorExtension.BostClassification B)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} (G : VectorExtension A) (R : G.points)
    {n : ℕ} (D : G.parameters (Fin n)) (hg : G.goodParameters D) :
    ∃ (log : G.points →+ (Fin n → L)), G.normalizedLog p D log ∧
    ∃ (B : AbelianVariety K) (i : B.variety ⟶ A.variety) (_ : IsMonHom i),
    IsClosedImmersion i.left ∧ (B.trivialExtension.pointMap A.trivialExtension i).range =
      componentIn (pointClosure (AddSubgroup.zmultiples (G.project (fieldSource K) R))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety) ∧
    ∃ (E : VectorExtension B), E.universal ∧
    ∃ (d : ℕ) (C : E.parameters (Fin d)) (hc : E.goodParameters C)
      (j : E.total ⟶ G.total) (_ : IsMonHom j), j ≫ G.projection = E.projection ≫ i ∧
    ∃ (a : ℕ) (Q : E.points) (c : Fin n → K), 0 < a ∧ B.cyclicDense (E.project (fieldSource K) Q) ∧
      G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 ∧
      log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c ∧
    ∃ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f ∧
    (∀ g, NormalizedLog p (algebraMap K L) g → g = f) ∧
    ∀ {t : ℕ} (u : Kˣ), (u : K) = p → ∀ α : Fin t → Kˣ,
    (let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    let w := fun i => (f (α i)).toAdd
    RingHom.ker (aeval (Sum.elim (log R) w) : MvPolynomial (Fin n ⊕ Fin t) K →ₐ[K] L) =
      Ideal.span (rename Sum.inl '' (affineEquation (fun i => (a : K)⁻¹ * c i) ''
        {v | v ᵥ* M = 0}) ∪ rename Sum.inr '' ((fun v : Fin t → ℤ =>
          affineEquation (0 : Fin t → K) (fun i => (v i : K))) ''
            {v | (∏ i, α i ^ v i) ∈ muInfinityPowers u})) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim (log R) w))) =
      ↑(M.rank + explicitToricRank u α)) ∧
    ∀ (g : Kˣ →* Multiplicative L) (b : K), (g u).toAdd = algebraMap K L b →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : Kˣ, ‖algebraMap K L (x : K) - 1‖ < ε → g x = f x) →
    ∃ v : Fin t → ℚ, (∀ i, IsPrimeValue p (algebraMap K L (α i : K)) (v i)) ∧
    let δ := Sum.elim (0 : Fin n → K) (fun i => (v i : K) * b)
    let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    let y := Sum.elim (log R) (fun i => (g (α i)).toAdd)
    RingHom.ker (aeval y : MvPolynomial (Fin n ⊕ Fin t) K →ₐ[K] L) =
      Ideal.comap (branchShift δ).toAlgHom
        (Ideal.span (rename Sum.inl '' (affineEquation (fun i => (a : K)⁻¹ * c i) ''
          {v | v ᵥ* M = 0}) ∪ rename Sum.inr '' ((fun v : Fin t → ℤ =>
            affineEquation (0 : Fin t → K) (fun i => (v i : K))) ''
              {v | (∏ i, α i ^ v i) ∈ muInfinityPowers u}))) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
      ↑(M.rank + explicitToricRank u α) := by
  obtain ⟨log,hl,B,i,hi,hm,hr,E,hE,d,C,hc,j,hj,hcomm,a,Q,c,ha,hy,hz,he,all⟩ :=
    arbitrary_joint_explicit main classification p hd G R D hg
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨f,hnf,uniq⟩ := normalized_log_exists_unique (local_norm p L).2.2.1 (algebraMap K L)
  refine ⟨log,hl,B,i,hi,hm,hr,E,hE,d,C,hc,j,hj,hcomm,a,Q,c,ha,hy,hz,he,f,hnf,uniq,?_⟩
  intro t u hu α
  refine ⟨all u hu α f hnf,?_⟩
  intro g b hb hnear
  rw [← toricRank_eq_explicit hnf u hu α]
  exact joint_toric_rank_branch main p hd E G hE j C hc D hg log hl R Q hy a ha c he
    u hu α f hnf g b hb hnear

#print axioms arbitrary_joint_explicit_all
end
end Q484.Rank
