import JActualTower1444Generic
import Q484.Curve.StackedGraph
namespace Q484.Curve
universe u
theorem tower1506PullbackJets {ι F : Type*} {K L : Type u}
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
    (deficient : ∃ i, r i < a i)
    (pull : ∀ i, (Fin (a i) → F) →ₗ[F] K)
    (inj : ∀ i, r i < a i → Function.Injective (pull i))
    (hvalue : ∀ i z, value i z = pull i (Pi.single z 1))
    (hderiv : ∀ i z, deriv i z = D (value i z)) : False := by
  obtain ⟨i, hi⟩ := deficient
  let u : Fin (a i) := ⟨0, by omega⟩
  let v : Fin (a i) := if htwo : 2 ≤ a i then ⟨1, htwo⟩ else u
  have hne : value i ≠ 0 := by
    intro hz
    have hu : (Pi.single u (1 : F) : Fin (a i) → F) = 0 := by
      apply inj i hi
      rw [← hvalue, hz, map_zero] <;> rfl
    have bad := congrFun hu u
    simp at bad
  refine tower1444GenericJets r a e M h hk value deriv hv hd D t ht i hi hne u v
    (hderiv i u) (hderiv i v) ?_
  intro htwo c d hcd
  have huv : u ≠ v := by
    intro he
    have he' := congrArg Fin.val he
    simp [u, v, htwo] at he'
  have hz : c • (Pi.single u (1 : F) : Fin (a i) → F) +
      d • (Pi.single v (1 : F) : Fin (a i) → F) = 0 := by
    apply inj i hi
    rw [map_add, map_smul, map_smul, map_zero, ← hvalue, ← hvalue]
    simpa only [Algebra.smul_def] using hcd
  constructor
  · simpa [Pi.single_apply, huv, Ne.symm huv] using congrFun hz u
  · simpa [Pi.single_apply, huv, Ne.symm huv] using congrFun hz v

#print axioms tower1506PullbackJets
end Q484.Curve
