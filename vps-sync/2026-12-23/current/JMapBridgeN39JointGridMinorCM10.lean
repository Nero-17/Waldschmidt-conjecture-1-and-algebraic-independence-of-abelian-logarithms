import Q484.Main.RationalRanks
import Q484.Local.RankMinor

namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

private theorem n39GridWitness {s n m : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ) :
    ∃ c : Fin s → Fin (min n m + 1),
      let T := ∑ i, ((c i).val : ℚ) • M i
      (fun z : Fin n × Fin m => T z.1 z.2) ∈
        Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) ∧
      T.rank = effectiveSpaceRank M := by
  let grid := fun c : Fin s → Fin (min n m + 1) =>
    effectiveRank (∑ i, ((c i).val : ℚ) • M i)
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨fun _ => ⟨0,Nat.succ_pos _⟩, Finset.mem_univ _⟩ grid
  refine ⟨c,?_⟩
  intro T
  constructor
  · refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun i => ((c i).val : ℚ),?_⟩
    funext z
    simp [T,Finset.sum_apply,Matrix.sum_apply]
  · exact (effectiveRank_eq T).symm.trans hc.symm

/- N39, TeX 4136–4146. Use this at the junction between the all-prime
rank statement and the rational computation. Pass refs, flux, seed, A, b
and x from the parent. For the resulting F,D and rational part V, N39_b
must run the actual Ganz encoding, prove termination, and supply its output
s,M and hspan. Specialize the final universal clause with those values.
No independence or positive rank is required of that output. -/
theorem n39JointGridMinorCM10 (refs : ClassicalReferences)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ)
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∃ r : ℕ, IsGreatest (Set.range (fun v : V =>
        (Matrix.of fun i j => v.val (i,j)).rank)) r ∧
        (∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          matrixHull ℚ (fun ij : Fin n × Fin m => basisLogMatrix A b p x ij.1 ij.2) = V ∧
          structuralRank ℚ (basisLogMatrix A b p x) = r ∧
          (basisLogMatrix A b p x).rank = r) ∧
        ∀ (s : ℕ) (M : Fin s → Matrix (Fin n) (Fin m) ℚ),
          Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V →
          ∃ c : Fin s → Fin (min n m + 1),
            let T := ∑ i, ((c i).val : ℚ) • M i
            (fun z : Fin n × Fin m => T z.1 z.2) ∈ V ∧
            T.rank = effectiveSpaceRank M ∧ effectiveSpaceRank M = r ∧
            (∃ (rows : Fin r → Fin n) (cols : Fin r → Fin m),
              (T.submatrix rows cols).det ≠ 0) ∧
            ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
              matrixHull ℚ (fun ij : Fin n × Fin m => basisLogMatrix A b p x ij.1 ij.2) = V ∧
              structuralRank ℚ (basisLogMatrix A b p x) = T.rank ∧
              (basisLogMatrix A b p x).rank = T.rank := by
  intro B
  obtain ⟨F,D,hD,hb,r,maximum,places⟩ := structural_ranks refs flux seed A b x
  refine ⟨F,D,hD,hb,r,maximum,places,?_⟩
  intro s M hspan
  have eff := effective_ranks refs flux seed A b x M F D hD hb hspan
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have align : effectiveSpaceRank M = r :=
    (eff 2).2.2.symm.trans (places 2).2.2.2
  obtain ⟨c,mem,rank⟩ := n39GridWitness M
  refine ⟨c,?_⟩
  intro T
  rw [hspan] at mem
  refine ⟨mem,rank,align,?_,?_⟩
  · have tr : T.rank = r := rank.trans align
    rw [← tr]
    exact Q484.Local.exists_rank_minor T
  · intro p hp
    exact ⟨(places p).1,(places p).2.1,(eff p).2.1.trans rank.symm,
      (eff p).2.2.trans rank.symm⟩

#print axioms n39JointGridMinorCM10
end
end Q484.Main
