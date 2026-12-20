import Q484.MixedSlots.ThreeShiftZeroNormalN7
import Q484.Crystal.TraceSlopeTelescope
namespace Q484.MixedSlots
open Q484.Crystal
theorem threeGridZeroTorsionNormN7 {V I G K : Type} [Field K] {M : V → Type}
    [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)] [∀ v, DecidableEq (M v)]
    (model : ∀ v, I → WeierstrassCurve.Affine (M v))
    (Q : ∀ v, G → ∀ i, (model v i).Point)
    (N : ℕ) (exc : V → Finset G)
    (normal : ∀ v g, g ∉ exc v → ∀ i,
      let x := affineCoords (model v i) (Q v g i) false
      let y := affineCoords (model v i) (Q v g i) true
      Q v g i ≠ 0 ∧ ‖12*(N:M v)^4*(x+(model v i).b₂/12)‖ ≤ 1 ∧
        ‖12*(N:M v)^4*(2*y+(model v i).a₁*x+(model v i).a₃)‖ ≤ 1)
    (recv : Finset V) (e : ∀ v, K →+* M v) (z : G → I × Fin 3 → K)
    (read : ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i,
      let x := affineCoords (model v i) (Q v g i) false
      let y := affineCoords (model v i) (Q v g i) true
      ∀ l : Fin 3, l ≠ 0 →
      e v (z g (i,(![2,0,1] : Fin 3 → Fin 3) l)) =
        (![e v (z g (i,2)),x+(model v i).b₂/12,
          2*y+(model v i).a₁*x+(model v i).a₃] : Fin 3 → M v) l)
    (sample : Finset G) [Add G] [DecidableEq G] (c : ℕ)
    (count : ∀ v (x : G), (sample.filter fun y => x+y ∈ exc v).card ≤ c)
    (labels : ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i,
      ∃ (φ : (Fin 2 → ZMod N) →+ (model v i).Point) (t : Fin 2 → ZMod N), Q v g i = φ t)
    (orbit : ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i,
      let T := Q v g i
      ∃ (R : (model v i).Point) (b : (model v i).Point → M v) (s : ℕ → M v),
        e v (z g (i,2)) = b T ∧
        ∀ j < N, b (R+(j+1) • T) = b (R+j • T) + b T - s j ∧
          ‖12*(N:M v)^3*s j‖ ≤ 1) :
    ∀ v, v ∉ recv → ∀ x : G,
      (sample.filter fun y => x+y ∈ exc v).card ≤ c ∧
      ∀ y ∈ sample, x+y ∉ exc v → ∀ i : I, ∀ l : Fin 3,
        ‖12*(N:M v)^4*e v (z (x+y) (i,l))‖ ≤ 1 := by
  apply threeShiftZeroNormalN7 model Q N exc normal recv e z read sample c count
  intro v hv g hg i
  obtain ⟨R,b,s,hb,step⟩ := orbit v hv g hg i
  refine ⟨_,hb,?_⟩
  obtain ⟨φ,t,eq⟩ := labels v hv g hg i
  have kill : N • Q v g i = 0 := by
    have ht : N • t = 0 := by
      funext k
      simp [Pi.smul_apply, nsmul_eq_mul]
    rw [eq, ← map_nsmul, ht, map_zero]
  have h := trace_slope_telescope_nsmul b R (Q v g i) N s kill
    (fun j hj => (step j hj).1)
  rw [nsmul_eq_mul] at h
  rw [show 12*(N:M v)^4*b (Q v g i) = 12*(N:M v)^3*((N:M v)*b (Q v g i)) by ring,
    h, Finset.mul_sum]
  have aux (u : Finset ℕ) (hu : ∀ j ∈ u, j < N) :
      ‖∑ j ∈ u, 12*(N:M v)^3*s j‖ ≤ 1 := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert j u hj ih =>
      rw [Finset.sum_insert hj]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (step j (hu j (Finset.mem_insert_self _ _))).2
          (ih (fun k hk => hu k (Finset.mem_insert_of_mem hk))))
  exact aux _ (fun _ hj => Finset.mem_range.mp hj)

#print axioms threeGridZeroTorsionNormN7
end Q484.MixedSlots
