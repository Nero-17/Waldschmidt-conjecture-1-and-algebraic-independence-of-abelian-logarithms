import Q484.MixedSlots.ThreeGridMarkedGlobalN7
import Q484.MixedSlots.ThreeGridMarkedSquareN7

namespace Q484.ChartPhysical
open NumberField IsDedekindDomain
open scoped NumberField

theorem threeGridMarkedSquareGlobalN7 {F ι : Type} [Field F] [NumberField F] [Fintype ι]
    (X Y βP : ι → F) :
    ∃ a : ℕ, 0 < a ∧
      (∀ (C : Type) [NormedField C] [IsUltrametricDist C] (σ : F →+* C) (i : ι),
        ‖(a:C)*σ (X i)‖ ≤ 1 ∧ ‖(a:C)*σ (Y i)‖ ≤ 1 ∧ ‖(a:C)*σ (βP i)‖ ≤ 1) ∧
      ∀ {K A : Type} [Field K] [NumberField K] (j : F →+* K)
        (z : A → ι × Fin 3 → K) (N : ℕ) (recv : Set (FinitePlace K))
        (exc : FinitePlace K → Finset A) {E : FinitePlace K → Type}
        [∀ v, NormedField (E v)] [∀ v, IsUltrametricDist (E v)] [∀ v, CharZero (E v)]
        (e : ∀ v, K →+* E v) (_ : ∀ v x, ‖e v x‖ = v x),
        (∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ i,
          ∃ t s xT xSum : E v,
            ‖12*(N:E v)^4*t‖ ≤ 1 ∧ ‖12*(N:E v)^2*xT‖ ≤ 1 ∧
            ‖12*(N:E v)^2*xSum‖ ≤ 1 ∧
            s^2 = xSum + e v (j (X i)) + xT ∧
            e v (z y (i,2)) = t + e v (j (βP i)) - s) →
        ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ i,
          v.maximalIdeal.valuation K (((a*(12*N^4):ℕ):K) * z y (i,2)) ≤ 1 := by
  obtain ⟨a,ha,small,_⟩ := threeGridMarkedGlobalN7 X Y βP
  refine ⟨a,ha,small,?_⟩
  intro K A _ _ j z N recv exc E _ _ _ e he data v hv y hy i
  obtain ⟨hx,_,hp⟩ := small (E v) ((e v).comp j) i
  obtain ⟨t,s,xT,xSum,ht,tx,sx,square,law⟩ := data v hv y hy i
  have h : FinitePlace.mk v.maximalIdeal (((a*(12*N^4):ℕ):K) * z y (i,2)) ≤ 1 := by
    rw [FinitePlace.mk_maximalIdeal, ← he, map_mul, map_natCast]
    exact threeGridMarkedSquareN7 a N t (e v (j (βP i))) s xT (e v (j (X i)))
      xSum _ ht hp tx hx sx square law
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_le_one_iff
    (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).mp (by exact_mod_cast h)

#print axioms threeGridMarkedSquareGlobalN7
end Q484.ChartPhysical
