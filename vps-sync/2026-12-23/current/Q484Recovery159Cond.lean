import JActualTower1752Conjugate

namespace Q484.Curve

theorem n47Recovery159Cond {G : Type*} [AddCommGroup G]
    (cm conjugate : G →+ G) (square : ∀ x, cm (cm x) = -x)
    (anti : ∀ x, conjugate (cm x) = -cm (conjugate x))
    (H : AddSubgroup (tower1752TraceKernel G))
    (fixed : ∀ x ∈ H, tower1752Lift conjugate x = x)
    (T : tower1752TraceKernel G) (hT : T ∈ H)
    (infiniteOrder : ∀ n : ℕ, 0 < n → n • T ≠ 0)
    {Place : Type*} (L : Place → Type*) [∀ v, Field (L v)]
    (logMap : ∀ v, G →+ L v) (imag : ∀ v, L v)
    (scalar : ∀ v x, logMap v (cm x) = imag v * logMap v x) :
    let logA := fun v (x : tower1752TraceKernel G) (j : Fin 5) => logMap v (x.val j)
    (∀ v (x : tower1752TraceKernel G), ∑ j, logA v x j = 0 ∧
      logA v (tower1752Lift cm x) = imag v • logA v x) ∧
    (∀ v, logA v (tower1752Lift cm T) ∈
      Submodule.span (L v) (logA v '' (H : Set (tower1752TraceKernel G)))) ∧
    (∀ n : ℕ, 0 < n → n • tower1752Lift cm T ∉ H) := by
  intro logA
  have compat (v) (x : tower1752TraceKernel G) :
      logA v (tower1752Lift cm x) = imag v • logA v x := by
    funext j
    exact scalar v (x.val j)
  refine ⟨fun v x => ⟨?_,compat v x⟩,?_,?_⟩
  · change ∑ j, logMap v (x.val j) = 0
    rw [← map_sum, show ∑ j, x.val j = 0 from x.property, map_zero]
  · intro v
    rw [compat]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨T,hT,rfl⟩
  · intro n hn h
    exact tower1752Conjugate cm conjugate square anti T (fixed T hT) infiniteOrder n hn
      (fixed _ h)

#print axioms n47Recovery159Cond
end Q484.Curve
