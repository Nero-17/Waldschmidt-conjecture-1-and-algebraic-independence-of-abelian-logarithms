import JActualTower1438Obstruction
import Q484.Curve.StackedGraph
namespace Q484.Curve
universe u
theorem tower1444GenericJets {ι F : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsAlgClosed F] [CharZero K]
    (r a : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (value deriv : ∀ j, Fin (a j) → K)
    (hv : ∀ j, (fun i => algebraMap K L (value j i)) ∈
      Submodule.span L (Set.range fun i => M j i))
    (hd : ∀ j, (fun i => algebraMap K L (deriv j i)) ∈
      Submodule.span L (Set.range fun i => M j i))
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (i : ι) (hi : r i < a i) (hne : value i ≠ 0)
    (u v : Fin (a i))
    (hu : deriv i u = D (value i u)) (hv' : deriv i v = D (value i v))
    (indep : 2 ≤ a i → ∀ c d : F,
      algebraMap F K c * value i u + algebraMap F K d * value i v = 0 →
      c = 0 ∧ d = 0) : False := by
  obtain ⟨x, hx, hg⟩ := stackedGraph a r e M h
  refine tower1438GraphObstruction r a x hx hk
    (fun j z => value j (e j z)) (fun j z => deriv j (e j z))
    ?_ ?_ D t ht i hi ?_ ((e i).symm u) ((e i).symm v) ?_ ?_ ?_
  · intro j q
    exact hg j (fun z => algebraMap K L (value j z)) (hv j) q
  · intro j q
    exact hg j (fun z => algebraMap K L (deriv j z)) (hd j) q
  · intro hz
    apply hne
    funext j
    simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using congrFun hz ((e i).symm j)
  · simpa only [Equiv.apply_symm_apply] using hu
  · simpa only [Equiv.apply_symm_apply] using hv'
  · simpa only [Equiv.apply_symm_apply] using indep

#print axioms tower1444GenericJets
end Q484.Curve
