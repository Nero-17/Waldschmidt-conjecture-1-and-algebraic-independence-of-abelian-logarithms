import JMapSevenN6Cutoff

namespace Q484.Projection

/-- N6Kodaira 在 N6CreationJet 的 annihilation 位置调用 n6FrameSeedClosed。
以实际局部框架给出 Ω、F、w 和分离性，以几何微分落实 localD，以有限个
种子截面的全纯代表落实 holo。伴随 adj、交换关系 rel 与 basisRep 仍由原几何给出。 -/
theorem n6FrameSeedClosed {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I E α : Type*} [AddCommGroup E] [Module ℝ E]
    (D : I → E →ₗ[ℝ] E) (Ω : α → Set V) (F : α → E →ₗ[ℝ] (V → ℂ))
    (w : α → I → V)
    (separate : ∀ u : E, (∀ k, ∀ x ∈ Ω k, F k u x = 0) → u = 0)
    (localD : ∀ k j u, ∀ x ∈ Ω k, F k (D j u) x = n6Dbar (F k u) x (w k j))
    {s : ℕ} (wSeed : Fin s → E)
    (holo : ∀ k i, ∀ x ∈ Ω k, DifferentiableAt ℂ (F k (wSeed i)) x) :
    ∀ j i, D j (wSeed i) = 0 := by
  intro j i
  apply separate
  intro k x hx
  rw [localD k j (wSeed i) x hx, n6Dbar, (holo k i x hx).fderiv_restrictScalars ℝ]
  let L := fderiv ℂ (F k (wSeed i)) x
  let v := w k j
  change (2 : ℝ)⁻¹ • (L v + Complex.I * L (Complex.I • v)) = 0
  rw [map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    add_neg_cancel, smul_zero]

#print axioms n6FrameSeedClosed
end Q484.Projection
