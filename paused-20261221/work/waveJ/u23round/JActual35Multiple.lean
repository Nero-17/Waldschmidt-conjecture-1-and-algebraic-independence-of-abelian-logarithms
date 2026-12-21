import JActual35
namespace Q484.Main
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open Q484.OneEquation Q484.Rank Q484.Spectral Q484.Tensor
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n : ℕ} {A B : AbelianVariety K}

theorem actual35_common_multiple (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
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
    (hz : G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0) :
    ∃ c : Fin n → K,
      G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 ∧
      log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c ∧
      (∀ m : ℕ, 0 < m →
        G.project (fieldSource K) ((m*a) • R - E.pointMap G j (m • Q)) = 0 ∧
        log ((m*a) • R - E.pointMap G j (m • Q)) = algebraMap K L ∘ (m • c) ∧
        (fun i => ((m*a : ℕ) : K)⁻¹ * (m • c) i) = (fun i => (a : K)⁻¹ * c i)) ∧
      let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
      RingHom.ker (aeval (log R) : MvPolynomial (Fin n) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun i => (a : K)⁻¹ * c i) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log R))) = M.rank := by
  obtain ⟨c,hz₀,hlog,hrest⟩ := affine_from_kernel refs flux seed p hd E G hE f C hc D hg
    log hl R hr j hcomm a ha Q hz
  refine ⟨c,hz₀,hlog,?_,hrest⟩
  intro m hm
  have he : (m*a) • R - E.pointMap G j (m • Q) = m • (a • R - E.pointMap G j Q) := by
    rw [map_nsmul, smul_sub, smul_smul]
  rw [he, map_nsmul, hz₀, smul_zero, map_nsmul, hlog]
  refine ⟨rfl,?_,?_⟩
  · funext i
    change m • (algebraMap K L (c i)) = algebraMap K L (m • c i)
    rw [map_nsmul]
  · funext i
    have hn : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
    change ((m*a : ℕ) : K)⁻¹ * (m • c i) = (a : K)⁻¹ * c i
    rw [nsmul_eq_mul, Nat.cast_mul, _root_.mul_inv_rev]
    rw [mul_assoc, inv_mul_cancel_left₀ hn]
end
end
end Q484.Main
