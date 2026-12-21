import Q484.Crystal.ExceptionNeroFirstVeluBaseExplicit
import Q484.Crystal.ExceptionNeroFirstVeluKernelComplex

namespace Q484.Crystal.NeroFirstCopy

theorem firstVeluKernelTransport {G H P Q U V D Z : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup D] [AddCommGroup Z]
    (ex : ℂ →+ G) (ey : ℂ →+ H) (px : ℂ →+ P) (py : ℂ →+ Q)
    (tx : U ≃+ P) (ty : V ≃+ Q) (vc : U →+ V) (a : ℂ)
    (ox : Function.Surjective ex) (oy : Function.Surjective ey)
    (op : Function.Surjective px) (oq : Function.Surjective py)
    (kx : ∀ z, ex z = 0 ↔ px z = 0) (ky : ∀ z, ey z = 0 ↔ py z = 0)
    (uniform : ∀ z, vc (tx.symm (px z)) = ty.symm (py (a*z)))
    (φ : D →+ Z) (ι : D → U)
    (native : Finite vc.ker ∧ Nat.card vc.ker = Nat.card φ.ker ∧
      ∃ e : φ.ker ≃+ vc.ker, ∀ x, (e x).val = ι x.val) :
    ∃ base : G →+ H, (∀ z, base (ex z) = ey (a*z)) ∧
      Finite base.ker ∧ Nat.card base.ker = Nat.card φ.ker ∧
      ∃ t : φ.ker ≃+ base.ker,
        (∀ x : φ.ker, ∀ z : ℂ, ex z = (t x).val ↔ tx (ι x.val) = px z) ∧
        (∀ [Fintype φ.ker] [Fintype base.ker] (f : G → ℂ),
          (∑ x : φ.ker, f (t x).val) = ∑ y : base.ker, f y.val) := by
  obtain ⟨base,hbase,e,he⟩ :=
    firstVeluBaseExplicit ex ey px py tx ty vc a ox oy op oq kx ky uniform
  obtain ⟨hfin,hcard,i,hi⟩ := native
  letI : Finite vc.ker := hfin
  let t := i.trans e.symm
  refine ⟨base,hbase,Finite.of_injective e e.injective,
    (Nat.card_congr e.toEquiv).trans hcard,t,?_,?_⟩
  · intro x z
    have rel (w : ℂ) (hw : ex w = (t x).val) : tx (ι x.val) = px w := by
      have h := he (t x) w hw
      change tx (e (e.symm (i x))).val = px w at h
      rw [e.apply_symm_apply,hi] at h
      exact h
    refine ⟨rel z,fun hz => ?_⟩
    obtain ⟨w,hw⟩ := ox (t x).val
    have hzw : px z = px w := hz.symm.trans (rel w hw)
    have hsub := (kx (z-w)).mpr (by rw [map_sub,hzw,sub_self])
    rw [map_sub,sub_eq_zero] at hsub
    exact hsub.trans hw
  · intro _ _ f
    exact t.toEquiv.sum_comp (fun y : base.ker => f y.val)

#print axioms firstVeluKernelTransport
end Q484.Crystal.NeroFirstCopy
