import Q484.SignedFull.DirectPsiManyMaskedStreamFamily
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Local MvPolynomial
theorem psiManyChooseShift {F V M A W : Type} [Field F] {d N J : ℕ} [NeZero N]
    (K L : W → Type) [∀ v, NormedField (K v)] [∀ v, NormedField (L v)]
    (σ : ∀ v, F →+* K v) (τ : ∀ v, K v →+* L v)
    (x : ∀ v, M → K v) (p : A → MvPolynomial V F)
    (gen : (Fin d → ZMod N) → V → (Fin d → ℕ) → F)
    (poly : A → (Fin d → ZMod N) → (Fin d → ℕ) → MvPolynomial M F)
    (P recvHeight : ℝ) :
    let I := Multiplicative (Fin d → ZMod N)
    ∀ (except : W → A → Finset I) (Row Geom : W → Equiv.Perm I → Prop),
    (∀ v, ∃ s : Equiv.Perm I, Row v s ∧ (Geom v s →
      ∀ u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      ‖(τ v).comp (σ v) (letterCoeff (p u) (gen y.toAdd) j) - eval (τ v ∘ x v)
        (MvPolynomial.map ((τ v).comp (σ v)) (poly u (s y).toAdd j))‖ ≤ (2:ℝ)^(-40*P) ∧
      ‖(τ v).comp (σ v) (letterCoeff (p u) (gen y.toAdd) j)‖ ≤ (2:ℝ)^recvHeight)) →
    ∃ shift : W → Equiv.Perm I, (∀ v, Row v (shift v)) ∧
    ((∀ v, Geom v (shift v)) →
      ∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      ‖(τ v).comp (σ v) (letterCoeff (p u) (gen y.toAdd) j) - eval (τ v ∘ x v)
        (MvPolynomial.map ((τ v).comp (σ v)) (poly u (shift v y).toAdd j))‖ ≤ (2:ℝ)^(-40*P) ∧
      ‖(τ v).comp (σ v) (letterCoeff (p u) (gen y.toAdd) j)‖ ≤ (2:ℝ)^recvHeight) := by
  intro I except Row Geom perPlace
  choose shift hrow hb using perPlace
  exact ⟨shift,hrow,fun geo v => hb v (geo v)⟩
#print axioms psiManyChooseShift
end Q484.Signed.Direct
