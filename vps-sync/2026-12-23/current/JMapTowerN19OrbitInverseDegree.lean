import Q484.Height.MarkInverse

namespace Q484.Height
open Q484.Crystal MvPolynomial

variable {I J K : Type*} [Field K]

private theorem n19DegreeScale {σ : Type*} (a : K) {p : MvPolynomial σ K}
    (hp : p.totalDegree ≤ 1) : (C a * p).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hp)

theorem n19OrbitInverseDegree (fst snd : J → I) (e n : K)
    (U : Matrix (Fin 2) (Fin 2) K) (v : I → K × K) (z : J → K)
    (hn : n ≠ 0) (hU : U.det ≠ 0) :
    ∃ (P Q : I → MvPolynomial (MarkIndex I J) K) (R : J → MvPolynomial (MarkIndex I J) K),
      (∀ i, (P i).totalDegree ≤ 1 ∧ (Q i).totalDegree ≤ 1) ∧
      (∀ j, (R j).totalDegree ≤ 1) ∧
      (∀ i, (P i).totalDegree ≤ 2 ∧ (Q i).totalDegree ≤ 2) ∧
      (∀ j, (R j).totalDegree ≤ 2) ∧
      ∀ m : MarkIndex I J → K,
        let u := fun i => (aeval m (P i), aeval m (Q i))
        let c := fun j => aeval m (R j)
        u = markSolveU n U v m ∧ c = markSolveC fst snd e n U v z m ∧
          markNormalized fst snd e n U v z u c = rawFrame U 1 m := by
  let L : I → Fin 2 → K → MvPolynomial (MarkIndex I J) K := fun i b r =>
    C ((n * U.det)⁻¹) * (C (-n) *
      (C (U b 0) * X (.inl (i,0)) + C (U b 1) * X (.inl (i,1))) - C r)
  let P := fun i => L i 0 (v i).1
  let Q := fun i => L i 1 (v i).2
  let R : J → MvPolynomial (MarkIndex I J) K := fun j =>
    C (U.det⁻¹) * (C (-n) * X (.inr j) - C (z j) -
      C e * (C (v (fst j)).1 * Q (snd j) - C (v (fst j)).2 * P (snd j)))
  have dl (i b r) : (L i b r).totalDegree ≤ 1 := by
    unfold L
    apply n19DegreeScale
    apply (totalDegree_sub_C_le _ _).trans
    apply n19DegreeScale
    exact (totalDegree_add _ _).trans (max_le
      (n19DegreeScale _ (totalDegree_X _).le) (n19DegreeScale _ (totalDegree_X _).le))
  have dp (i) : (P i).totalDegree ≤ 1 := dl i 0 (v i).1
  have dq (i) : (Q i).totalDegree ≤ 1 := dl i 1 (v i).2
  have dr (j) : (R j).totalDegree ≤ 1 := by
    unfold R
    apply n19DegreeScale
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_sub_C_le _ _).trans (n19DegreeScale _ (totalDegree_X _).le)
    · apply n19DegreeScale
      exact (totalDegree_sub _ _).trans (max_le
        (n19DegreeScale _ (dq (snd j))) (n19DegreeScale _ (dp (snd j))))
  refine ⟨P,Q,R,fun i => ⟨dp i,dq i⟩,dr,
    fun i => ⟨(dp i).trans (by decide),(dq i).trans (by decide)⟩,
    fun j => (dr j).trans (by decide),?_⟩
  intro m u c
  have hu : u = markSolveU n U v m := by
    funext i
    apply Prod.ext <;>
      simp [u,P,Q,L,markSolveU,Matrix.mulVec,dotProduct,Fin.sum_univ_two,div_eq_mul_inv] <;>
      ring
  have hc : c = markSolveC fst snd e n U v z m := by
    funext j
    rw [markSolveC, ← hu]
    simp [c,R,markDet,u,div_eq_mul_inv] <;> ring
  exact ⟨hu,hc,(markNormalized_iff fst snd e n U v z hn hU m u c).mpr ⟨hu,hc⟩⟩

#print axioms n19OrbitInverseDegree
end Q484.Height
