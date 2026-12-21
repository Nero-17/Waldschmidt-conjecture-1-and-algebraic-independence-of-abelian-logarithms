import JActualTower1438Graph
import Q484.Curve.CurveConstants
namespace Q484.Curve
open Module
universe u
theorem tower1438GraphObstruction {ι F : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (r a : ι → ℕ)
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (value deriv : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) → K)
    (hv : ∀ j q, algebraMap K L (value j (.inr q)) =
      ∑ t, algebraMap K L (value j (.inl t)) * x ⟨j, t, q⟩)
    (hd : ∀ j q, algebraMap K L (deriv j (.inr q)) =
      ∑ t, algebraMap K L (deriv j (.inl t)) * x ⟨j, t, q⟩)
    [IsAlgClosed F] [CharZero K]
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (i : ι) (hi : r i < a i) (hne : value i ≠ 0)
    (u v : Fin (r i) ⊕ Fin (a i - r i))
    (hu : deriv i u = D (value i u)) (hv' : deriv i v = D (value i v))
    (indep : 2 ≤ a i → ∀ c d : F,
      algebraMap F K c * value i u + algebraMap F K d * value i v = 0 →
      c = 0 ∧ d = 0) : False := by
  have hD : D ≠ 0 := by
    intro h
    rw [h] at ht
    exact zero_ne_one (by simpa using ht : (0 : K) = 1)
  have constants := curve_derivation_constants hk D hD
  have hderiv : 2 ≤ a i → deriv i ∉ Submodule.span K {value i} := by
    intro ha hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have minor : value i u * deriv i v - value i v * deriv i u ≠ 0 := by
      rw [hu, hv']
      let x := value i u
      let y := value i v
      change x * D y - y * D x ≠ 0
      have h : ∀ c d : F, algebraMap F K c * x + algebraMap F K d * y = 0 →
          c = 0 ∧ d = 0 := indep ha
      have hx : x ≠ 0 := by
        intro hz
        exact one_ne_zero (h 1 0 (by simp [hz])).1
      have hd : D (y / x) ≠ 0 := by
        intro hz
        obtain ⟨c, hc⟩ := constants _ hz
        have hy : y = algebraMap F K c * x := (div_eq_iff hx).mp hc
        exact one_ne_zero (h (-c) 1 (by rw [map_neg, map_one, one_mul, neg_mul, ← hy, neg_add_cancel])).2
      have hm : y / x * x = y := div_mul_cancel₀ y hx
      have hp : D y = y / x * D x + x * D (y / x) := by
        calc
          D y = D (y / x * x) := congrArg D hm.symm
          _ = _ := by rw [D.leibniz]; simp only [smul_eq_mul]
      have hid : x * D y - y * D x = x * x * D (y / x) := by
        rw [hp]
        calc
          _ = (y / x * x - y) * D x + x * x * D (y / x) := by ring
          _ = _ := by rw [hm]; ring
      rw [hid]
      exact mul_ne_zero (mul_ne_zero hx hx) hd
    
    apply minor
    rw [← hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  let s := fun j => finrank K (Submodule.span K {value j, deriv j})
  obtain ⟨hsub, d, hdom, hf⟩ := tower1438Graph r a x hx hk value deriv hv hd
  have inc : Submodule.span K {value i} ≤ Submodule.span K {value i, deriv i} :=
    Submodule.span_mono (by intro z hz; simp only [Set.mem_singleton_iff] at hz; simp [hz])
  have one : finrank K (Submodule.span K {value i}) = 1 := finrank_span_singleton hne
  apply hits_jet_obstruction r a s d hsub hdom hf i hi
  · have h := Submodule.finrank_mono inc
    rw [one] at h
    exact h
  · intro ha
    have strict : Submodule.span K {value i} < Submodule.span K {value i, deriv i} := by
      refine lt_of_le_not_ge inc ?_
      intro le
      exact hderiv ha (le (Submodule.subset_span (by simp)))
    have h := Submodule.finrank_lt_finrank_of_lt strict
    rw [one] at h
    exact h

#print axioms tower1438GraphObstruction
end Q484.Curve
