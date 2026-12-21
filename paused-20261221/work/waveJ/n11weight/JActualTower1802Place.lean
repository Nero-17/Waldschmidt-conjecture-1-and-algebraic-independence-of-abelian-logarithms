import JActualTower1752Conjugate
namespace Q484.Curve

theorem tower1802Place {G : Type*} [AddCommGroup G]
    (cm conjugate : G →+ G) (square : ∀ x, cm (cm x) = -x)
    (anti : ∀ x, conjugate (cm x) = -cm (conjugate x))
    (H : AddSubgroup (tower1752TraceKernel G))
    (fixed : ∀ x ∈ H, tower1752Lift conjugate x = x)
    (T : tower1752TraceKernel G) (hT : T ∈ H)
    (infiniteOrder : ∀ n : ℕ, 0 < n → n • T ≠ 0)
    {Place : Type*} (L : Place → Type*) [∀ v, Field (L v)]
    (logMap : ∀ v, G →+ L v)
    (imag : ∀ v, L v)
    (scalar : ∀ v x, logMap v (cm x) = imag v * logMap v x) :
    (∀ v, (fun i => logMap v ((tower1752Lift cm T).val i)) ∈
      Submodule.span (L v) ((fun x : tower1752TraceKernel G => fun i => logMap v (x.val i))
        '' (H : Set (tower1752TraceKernel G)))) ∧
    (∀ n : ℕ, 0 < n → n • tower1752Lift cm T ∉ H) := by
  constructor
  · intro v
    have he : (fun i => logMap v ((tower1752Lift cm T).val i)) =
        imag v • (fun i => logMap v (T.val i)) := by
      funext i
      exact scalar v (T.val i)
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T,hT,rfl⟩)
  · intro n hn hm
    exact tower1752Conjugate cm conjugate square anti T (fixed T hT) infiniteOrder n hn
      (fixed _ hm)

#print axioms tower1802Place
end Q484.Curve
