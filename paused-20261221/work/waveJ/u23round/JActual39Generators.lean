import Q484.Main.RationalRanks
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

def actual39_decode_matrix {n m s : ℕ} (e : Fin s → Fin n → Fin m → ℤ × ℕ) :
    Fin s → Matrix (Fin n) (Fin m) ℚ :=
  fun i => Matrix.of fun u v => ((e i u v).1 : ℚ) / ((e i u v).2 : ℚ)

theorem actual39_decoded_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n : ℕ}
    {m s : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) (e : Fin s → Fin n → Fin m → ℤ × ℕ)
    (F : FamilyGeometry (baseChangeAbelian (AlgebraicClosure ℚ) A) (geometricTuple A x))
    (D : (baseChangeAbelian (AlgebraicClosure ℚ) A).parameters (Fin n))
    (hD : (baseChangeAbelian (AlgebraicClosure ℚ) A).goodParameters D)
    (hb : rationalBasisChart (AlgebraicClosure ℚ) A b D)
    (hmem : ∀ i, (fun z : Fin n × Fin m => actual39_decode_matrix e i z.1 z.2) ∈
      rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))))
    (hgen : ∀ y ∈ rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D))),
       ∃ c : Fin s → ℚ, ∀ z : Fin n × Fin m,
         y z = ∑ i, c i * actual39_decode_matrix e i z.1 z.2) :
    ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
      structuralRank ℚ (basisLogMatrix A b p x) = effectiveSpaceRank (actual39_decode_matrix e) ∧
      (basisLogMatrix A b p x).rank = effectiveSpaceRank (actual39_decode_matrix e) := by
  apply effective_ranks refs flux seed A b x (actual39_decode_matrix e) F D hD hb
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hmem i
  · intro y hy
    obtain ⟨c,hc⟩ := hgen y hy
    have heq : y = ∑ i, c i •
        (fun z : Fin n × Fin m => actual39_decode_matrix e i z.1 z.2) := by
      funext z
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc z
    rw [heq]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,rfl⟩

theorem actual39_choice_independent {m n s t : ℕ} (A : AbelianVariety ℚ)
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) (x : Fin m → A.points)
    (M : Fin s → Matrix (Fin n) (Fin m) ℚ) (N : Fin t → Matrix (Fin n) (Fin m) ℚ)
    (hM : ∀ (p : ℕ) [Fact p.Prime], (basisLogMatrix A b p x).rank = effectiveSpaceRank M)
    (hN : ∀ (p : ℕ) [Fact p.Prime], (basisLogMatrix A b p x).rank = effectiveSpaceRank N) :
    effectiveSpaceRank M = effectiveSpaceRank N := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (hM 2).symm.trans (hN 2)
end
end Q484.Main
