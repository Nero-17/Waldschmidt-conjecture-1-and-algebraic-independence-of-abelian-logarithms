import JMapTowerN19OrbitInverseDegree
import Q484.Height.Heisenberg

namespace Q484.Height
open Q484.Crystal MvPolynomial Matrix

variable {I G K : Type} [LinearOrder I] [Fintype I] [Group G] [Field K]

private theorem n19UndoRescale {n x y : K} (hn : n ≠ 0) (h : -x / n = y) :
    x = -n * y := by
  calc
    x = -(-x) := (neg_neg x).symm
    _ = -(y * n) := congrArg Neg.neg ((div_eq_iff hn).mp h)
    _ = -n * y := by ring

private theorem n19RawNormalize (e n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (w : Col I (PairIndex I) → K) (hs : w .scalar = U.det)
    (hm : ∀ a b, w (.moving a b) = U a b)
    (hf : ∀ a b, w (.fixed a b) = U a b)
    (u : I → K × K) (c : PairIndex I → K) :
    markRescale n (heisenberg e n u c w) =
      markNormalized (fun j : PairIndex I => j.val.1) (fun j => j.val.2) e n U
        (fun i => (w (.log i 0), w (.log i 1))) (fun j => w (.center j)) u c := by
  funext a
  cases a with
  | scalar => exact hs
  | moving a b => exact hm a b
  | fixed a b => exact hf a b
  | log i b =>
    fin_cases b <;> simp [markRescale, heisenberg, rawMarkAction, markNormalized, markShift, hs]
  | center j =>
    simp only [markRescale, heisenberg, rawMarkAction, markNormalized, markCentral, markDet, hs]

/- Conditional bridge for N19orbit, TeX 2233–2242. At the step producing
Y(Γ) before evaluating the marked form, instantiate ρ and lifts with the
same N18 action and simultaneous lifts (including its flux and seed data).
Discharge he, hn, ht at the selected prime, and hU, hs, hm, hf with the
period matrix, determinant and duplicated columns of the original w.
Specialize m to the original shifts. These parameters must be supplied
by the original declarations and the N19orbit call rechecked there. -/
theorem n19OrbitRawWitness (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2 : K) ≠ 0)
    (ρ : G →* Equiv.Perm (Col I (PairIndex I) → K))
    (lifts : ∀ u : I → K × K, ∃ (g : G) (c : PairIndex I → K),
      ∀ x, ρ g x = heisenberg e n u c x)
    (U : Matrix (Fin 2) (Fin 2) K) (hU : U.det ≠ 0)
    (w : Col I (PairIndex I) → K) (hs : w .scalar = U.det)
    (hm : ∀ a b, w (.moving a b) = U a b)
    (hf : ∀ a b, w (.fixed a b) = U a b) :
    ∃ (P Q : I → MvPolynomial (MarkIndex I (PairIndex I)) K)
      (R : PairIndex I → MvPolynomial (MarkIndex I (PairIndex I)) K),
      (∀ i, (P i).totalDegree ≤ 1 ∧ (Q i).totalDegree ≤ 1) ∧
      (∀ j, (R j).totalDegree ≤ 1) ∧
      ∀ m : MarkIndex I (PairIndex I) → K,
        let u := fun i => (aeval m (P i), aeval m (Q i))
        let c := fun j => aeval m (R j)
        ∃ g : G, (∀ x, ρ g x = heisenberg e n u c x) ∧
          markRescale n (ρ g w) = rawFrame U 1 m ∧
          ρ g w .scalar = U.det ∧
          (∀ a b, ρ g w (.moving a b) = U a b) ∧
          (∀ a b, ρ g w (.fixed a b) = U a b) ∧
          (∀ i a, ρ g w (.log i a) = -n * (U *ᵥ (fun b => m (.inl (i,b)))) a) ∧
          (∀ j, ρ g w (.center j) = -n * m (.inr j)) := by
  obtain ⟨P,Q,R,hPQ,hR,_,_,solve⟩ := n19OrbitInverseDegree
    (fun j : PairIndex I => j.val.1) (fun j => j.val.2) e n U
    (fun i => (w (.log i 0), w (.log i 1))) (fun j => w (.center j)) hn hU
  refine ⟨P,Q,R,hPQ,hR,?_⟩
  intro m u c
  obtain ⟨g,hg⟩ := heisenberg_full e n he hn ht ρ lifts u c
  have eq : markRescale n (ρ g w) = rawFrame U 1 m := by
    rw [hg w, n19RawNormalize e n U w hs hm hf u c]
    exact (solve m).2.2
  refine ⟨g,hg,eq,?_,?_,?_,?_,?_⟩
  · rw [hg w]
    exact hs
  · intro a b
    rw [hg w]
    exact hm a b
  · intro a b
    rw [hg w]
    exact hf a b
  · intro i a
    apply n19UndoRescale hn
    simpa only [markRescale, rawFrame, mul_one] using congrFun eq (.log i a)
  · intro j
    apply n19UndoRescale hn
    exact congrFun eq (.center j)

#print axioms n19OrbitRawWitness
end Q484.Height
