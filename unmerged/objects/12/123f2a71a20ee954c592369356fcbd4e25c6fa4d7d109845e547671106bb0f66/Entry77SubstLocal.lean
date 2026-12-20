import Q484.Katz.Entry77SubstMass
import Q484.Katz.Entry77SubstDegree
import Q484.Tensor.LocalPath

namespace Q484.Katz
open MvPolynomial Q484.Tensor Q484.HeightGrid NumberField

theorem entry77SubstLocal {F V Ξ Y : Type} [Field F] [NumberField F] [Fintype Y]
    {K : V → Type} [∀ v, NormedField (K v)] (e : Fin 5 ↪ Entry77V)
    (σ : ∀ v, F →+* K v) (T : ∀ v, Matrix (Fin 2) (Fin 2) (K v))
    (hT : ∀ v, (T v).det = 1)
    (P : V → Ξ → Y → Y → MvPolynomial Entry77V F)
    (raw : ∀ v, Ξ → Y → Y → K v) (receiving : Prop)
    {D : ℕ} {den : Ideal (𝓞 F)} {mass H ε : ℝ}
    (hd : ∀ v l i j, (P v l i j).totalDegree ≤ D)
    (hc : ∀ v l i j, gridIdealClear den (P v l i j))
    (ha : ∀ v (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (P v l i j) ≤ mass)
    (hp : receiving → ∀ v l i j, localPair H ε (raw v l i j)
      (eval (entry77Pt (T v)) (MvPolynomial.map (σ v) (P v l i j)))) :
    let Q := fun v l i j => entry77Subst e (P v l i j)
    ∃ pt : ∀ v, Entry77V → K v,
      (∀ v l i j, (Q v l i j).totalDegree ≤ 5*D) ∧
      (∀ v l i j, gridIdealClear den (Q v l i j)) ∧
      (∀ v (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (Q v l i j) ≤ 32^D * mass) ∧
      (receiving → ∀ v l i j, localPair H ε (raw v l i j)
        (eval (pt v) (MvPolynomial.map (σ v) (Q v l i j)))) ∧
      ∀ v (p : MvPolynomial Entry77V F),
        eval (pt v) (MvPolynomial.map (σ v) (entry77Subst e p)) =
        eval (entry77Pt (T v)) (MvPolynomial.map (σ v) p) := by
  intro Q
  choose pt eq using fun v => entry77Subst_true e (σ v) (T v) (hT v)
  refine ⟨pt, fun v l i j => (entry77Subst_degree e _).trans (Nat.mul_le_mul_left 5 (hd v l i j)),
    fun v l i j => entry77Subst_clear e (hc v l i j),
    fun v τ l i => entry77SubstRow τ e (P v l i) (hd v l i) (ha v τ l i), ?_, eq⟩
  intro h v l i j
  unfold Q
  rw [eq]
  exact hp h v l i j

#print axioms entry77SubstLocal
end Q484.Katz
