import Q484.SignedFull.KatoActualExtend28
import Q484.SignedFull.KatoTensorLocate28
namespace Q484.Signed
open scoped TensorProduct
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
theorem katoTransport28 {p : ℕ} [Fact p.Prime] {D U H V : Type}
    [AddCommGroup D] [AddCommGroup U] [AddCommGroup H] [AddCommGroup V]
    [Module ℤ_[p] D] [Module ℤ_[p] U] [Module ℤ_[p] H] [Module ℤ_[p] V]
    [Module ℚ_[p] H] [Module ℚ_[p] V]
    [Module (PowerSeries ℤ_[p]) D] [Module (PowerSeries ℤ_[p]) U]
    [Module (PowerSeries ℤ_[p]) H] [Module (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) U]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) H]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] ℚ_[p] H] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (f : D →ₗ[PowerSeries ℤ_[p]] H) (g : U →ₗ[PowerSeries ℤ_[p]] V)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) f]
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) g]
    {R : D →+ U} {C : U →+ D} {A : (ZMod p)ˣ → U →+ U}
    (extend : katoExtension28 p R C A)
    (sd : ∀ x : D, (∀ n : ℕ, ∃ y : D, (p ^ n : ℕ) • y = x) → x = 0)
    (su : ∀ x : U, (∀ n : ℕ, ∃ y : U, (p ^ n : ℕ) • y = x) → x = 0) :
    ∃ (act : (ZMod p)ˣ →* (V ≃ₗ[ℚ_[p]] V)) (res : H →ₗ[ℚ_[p]] V) (cor : V →ₗ[ℚ_[p]] H),
      (∀ b, res (f b) = g (R b)) ∧ (∀ b, cor (g b) = f (C b)) ∧
      (∀ x b, act x (g b) = g (A x b)) := by
  obtain ⟨e,he⟩ := katoTensorLocate28 (p := p) f
  obtain ⟨i,hi⟩ := katoTensorLocate28 (p := p) g
  unfold katoExtension28 at extend
  obtain ⟨r,c,a,hr,hc,ha⟩ := extend sd su
  let act : (ZMod p)ˣ →* (V ≃ₗ[ℚ_[p]] V) :=
    { toFun := fun x => (i.symm.trans (a x)).trans i
      map_one' := by
        apply LinearEquiv.ext
        intro v
        change i (a 1 (i.symm v)) = v
        rw [map_one]
        exact i.apply_symm_apply v
      map_mul' := by
        intro x y
        apply LinearEquiv.ext
        intro v
        change i (a (x*y) (i.symm v)) = i (a x (i.symm (i (a y (i.symm v)))))
        rw [map_mul, i.symm_apply_apply]
        rfl }
  refine ⟨act, i.toLinearMap.comp (r.comp e.symm.toLinearMap),
    e.toLinearMap.comp (c.comp i.symm.toLinearMap), ?_, ?_, ?_⟩
  · intro b
    change i (r (e.symm (f b))) = g (R b)
    rw [← he, e.symm_apply_apply, hr, hi]
  · intro b
    change e (c (i.symm (g b))) = f (C b)
    rw [← hi, i.symm_apply_apply, hc, he]
  · intro x b
    change i (a x (i.symm (g b))) = g (A x b)
    rw [← hi b, i.symm_apply_apply, ha, hi]

#print axioms katoTransport28
end Q484.Signed
