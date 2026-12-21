import Q484.Rank.JointExplicitAll
import JActual35Multiple
open Q484.Main Q484.OneEquation Q484.Spectral Q484.Tensor
namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Mixed MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

set_option maxHeartbeats 1800000 in
theorem joint_with_same_multiples
    (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) (main : allPlacesMixedLogarithm)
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
    (∀ m : ℕ, 0 < m →
      G.project (fieldSource K) ((m*a) • R - E.pointMap G j (m • Q)) = 0 ∧
      log ((m*a) • R - E.pointMap G j (m • Q)) = algebraMap K L ∘ (m • c) ∧
      (fun i => ((m*a : ℕ) : K)⁻¹ * (m • c) i) = (fun i => (a : K)⁻¹ * c i)) ∧
    (let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j));
      RingHom.ker (aeval (log R) : MvPolynomial (Fin n) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun i => (a : K)⁻¹ * c i) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log R))) = M.rank) ∧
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
    arbitrary_joint_explicit_all main classification p hd G R D hg
  letI : IsClosedImmersion i.left := hm
  obtain ⟨c',_,he',hmul,haff⟩ := Q484.Main.actual35_common_multiple refs flux seed p hd E G hE i C hc D hg log hl R hr j hcomm a ha Q hz
  have eq : c' = c := by
    funext k
    exact (algebraMap K L).injective (congrFun (he'.symm.trans he) k)
  subst c'
  exact ⟨log,hl,B,i,hi,hm,hr,E,hE,d,C,hc,j,hj,hcomm,a,Q,c,ha,hy,hz,he,hmul,haff,all⟩
end
end Q484.Rank
