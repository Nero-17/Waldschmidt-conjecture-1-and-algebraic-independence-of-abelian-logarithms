import Q484.Unnumbered.Jac
import Q484.Curve.PivotRows
import Q484.Curve.Jet

namespace Q484.Curve
open Module PowerSeries
universe u

/-- On the transcendental branch the function field embeds in the local
field. A single pullback row in each block suffices for the rank gap. -/
theorem jac_trans_reduced {F ι E : Type*} {K L : Type u}
    [Field F] [Field K] [Field L] [CharZero L] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] [Fintype ι]
    [AddCommGroup E] [Module L E]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (n b m g rank : ℕ) (hg : g = Fintype.card ι * n * (b * n))
    (hr : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g)
    (x : (Σ _ : ι, Fin (m*n) × Fin (b*n-m*n)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (e : (Fin (m*n) ⊕ Fin (b*n-m*n)) ≃ Fin (b*n))
    (R : ι → E →ₗ[L] (Fin (b*n) → L))
    (graph : ∀ y ∈ V, ∀ j q, R j y (e (.inr q)) =
      ∑ i, R j y (e (.inl i)) * x ⟨j,i,q⟩)
    (A : ι → (Fin (b*n) → F) →ₗ[F] K) (hinj : ∀ j, Function.Injective (A j))
    (t : L) (ht : t ≠ 0)
    (he : ∀ j p, R j (differentialCoeffs c 0) p =
      t * algebraMap K L (A j (Pi.single p 1))) :
    annihilatorIdeal V c = RingHom.ker (constantCoeff (R := L)) := by
  have hw : 0 < b*n := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at hg; omega
  let row (j : ι) := fun p => A j (Pi.single (e p) 1)
  let U (j : ι) := Submodule.span K ({row j} : Set ((Fin (m*n) ⊕ Fin (b*n-m*n)) → K))
  have pos (j : ι) : 1 ≤ finrank K (U j) := by
    apply jet_positive (U j) (x := row j) (Submodule.subset_span (Set.mem_singleton _))
    intro h
    let p : Fin (b*n) := ⟨0,hw⟩
    have h0 : A j (Pi.single p 1) = 0 := by
      simpa only [row, Equiv.apply_symm_apply,Pi.zero_apply] using congrFun h (e.symm p)
    have h1 := hinj j (h0.trans (map_zero (A j)).symm)
    simpa using congrFun h1 p
  refine jac_local_reduced (ι := ι) V c hzero
    (⊥ : Submodule L E).subtype.toAddMonoidHom
    (fun v _ => Subtype.ext (show v.val = 0 from v.property))
    n b m g rank hg hr hgap (Or.inr ⟨_,pos,?_⟩)
  intro hc
  apply curve_arbitrary_incidence (fun _ => m*n) (fun _ => b*n) x hx hk U
  intro j z hz q
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have h := graph _ hc j q
  simp only [he,mul_assoc,← Finset.mul_sum] at h
  have eq := mul_left_cancel₀ ht h
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← Finset.mul_sum,row,eq]

#print axioms jac_trans_reduced
end Q484.Curve
