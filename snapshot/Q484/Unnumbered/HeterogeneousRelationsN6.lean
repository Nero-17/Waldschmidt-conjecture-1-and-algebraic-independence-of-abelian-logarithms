import Q484.Rank.ExtensionAnyLift
import Q484.Unnumbered.HeterogeneousN6

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {I : Type} [Fintype I]

theorem heterogeneous_relations (main : allPlacesUniversalLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : I → AbelianVariety K) (G : ∀ i, VectorExtension (A i)) (R : ∀ i, (G i).points)
    (B : AbelianVariety K) (E : VectorExtension B) (hE : E.universal)
    (a : ℕ) (ha : 0 < a) (Q : E.points)
    (hdense : B.cyclicDense (E.project (fieldSource K) Q))
    (j : ∀ i, E.total ⟶ (G i).total) [∀ i, IsMonHom (j i)]
    (hz : ∀ i, (G i).project (fieldSource K) (a • R i - E.pointMap (G i) (j i) Q) = 0)
    {d : ℕ} (C : E.parameters (Fin d)) (hc : E.goodParameters C)
    {n : I → ℕ} (D : ∀ i, (G i).parameters (Fin (n i))) (hg : ∀ i, (G i).goodParameters (D i))
    (log : ∀ i, (G i).points →+ (Fin (n i) → L)) (hl : ∀ i, (G i).normalizedLog p (D i) (log i)) :
    ∃ c : ∀ i, Fin (n i) → K,
      (∀ i, log i (a • R i - E.pointMap (G i) (j i) Q) = algebraMap K L ∘ c i) ∧
      let M : Matrix (Σ i, Fin (n i)) (Fin d) K := fun u =>
        E.coordinateMatrix C hc ((D u.1).pull (j u.1) (MonObj.one_comp (X := fieldSource K) (j u.1))) u.2
      let y := fun u : Σ i, Fin (n i) => log u.1 (R u.1) u.2
      RingHom.ker (aeval y : MvPolynomial (Σ i, Fin (n i)) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun u : Σ i, Fin (n i) => (a : K)⁻¹ * c u.1 u.2) ''
          {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = M.rank := by
  choose c hv using fun i => kernel_log (G i) (D i) (hg i) p
    (Fact.out : p.Prime).pos (local_norm p L).2.2.1 (log i) (hl i) _ (hz i)
  refine ⟨c,hv,?_⟩
  intro M y
  obtain ⟨l,hn,hi⟩ := (main K p L hd B E hE).2 d C hc
  apply affine_relations M _ _ _ (independent_div_nat (l Q) (hi Q hdense) a ha)
  funext u
  obtain ⟨i,r⟩ := u
  have h := E.normalizedLog_natural C hc (G i) (j i) (D i) (hg i) p l hn (log i) (hl i) Q
  have hv' := hv i
  rw [map_sub, map_nsmul, h, sub_eq_iff_eq_add] at hv'
  have e := congrFun hv' r
  rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul L, smul_eq_mul] at e
  dsimp only [y,M]
  rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : L) ≠ 0) (log i (R i) r), e]
  simp only [Pi.add_apply, Function.comp_apply, mul_add, map_mul, map_inv₀, map_natCast,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)

theorem heterogeneous_all (main : allPlacesUniversalLogarithm)
    (classification : ∀ B : AbelianVariety K, VectorExtension.BostClassification B)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : I → AbelianVariety K) (G : ∀ i, VectorExtension (A i)) (R : ∀ i, (G i).points)
    {n : I → ℕ} (D : ∀ i, (G i).parameters (Fin (n i))) (hg : ∀ i, (G i).goodParameters (D i)) :
    ∃ log : ∀ i, (G i).points →+ (Fin (n i) → L),
      (∀ i, (G i).normalizedLog p (D i) (log i)) ∧
    ∃ (B : AbelianVariety K) (E : VectorExtension B), E.universal ∧
    ∃ (d : ℕ) (C : E.parameters (Fin d)) (hc : E.goodParameters C)
      (a : ℕ) (Q : E.points), 0 < a ∧ B.cyclicDense (E.project (fieldSource K) Q) ∧
    ∃ (j : ∀ i, E.total ⟶ (G i).total) (_ : ∀ i, IsMonHom (j i)),
      (∀ i, (G i).project (fieldSource K) (a • R i - E.pointMap (G i) (j i) Q) = 0) ∧
    ∃ c : ∀ i, Fin (n i) → K,
      (∀ i, log i (a • R i - E.pointMap (G i) (j i) Q) = algebraMap K L ∘ c i) ∧
      let M : Matrix (Σ i, Fin (n i)) (Fin d) K := fun u =>
        E.coordinateMatrix C hc ((D u.1).pull (j u.1) (MonObj.one_comp (X := fieldSource K) (j u.1))) u.2
      let y := fun u : Σ i, Fin (n i) => log u.1 (R u.1) u.2
      RingHom.ker (aeval y : MvPolynomial (Σ i, Fin (n i)) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun u : Σ i, Fin (n i) => (a : K)⁻¹ * c u.1 u.2) ''
          {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = M.rank := by
  choose log hl using fun i => ((G i).exists_unique_normalizedLog (L := L) p (D i) (hg i)).exists
  obtain ⟨B,E,hE,d,C,hc,a,Q,ha,hdense,j,hj,hz⟩ :=
    heterogeneous_lifts main classification p hd A G R
  letI : ∀ i, IsMonHom (j i) := hj
  exact ⟨log,hl,B,E,hE,d,C,hc,a,Q,ha,hdense,j,hj,hz,
    heterogeneous_relations main p hd A G R B E hE a ha Q hdense j hz C hc D hg log hl⟩

#print axioms heterogeneous_relations
#print axioms heterogeneous_all
end
end Q484.Rank
