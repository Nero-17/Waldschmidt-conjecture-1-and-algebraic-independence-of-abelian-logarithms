import Q484.HeightFull.MarkedUnitRow
namespace Q484.Height.MarkedUnit
open NumberField Filter MvPolynomial Real

variable {K L I D J : Type} [Field K] [NumberField K] [NormedField L] [Algebra K L]
  [Fintype D] [Finite J]

theorem closed_representatives {T : Type} (R : J → Type) [∀ j, CommRing (R j)]
    [∀ j, Algebra K (R j)] (q : ∀ j, MvPolynomial T K →ₐ[K] R j)
    (closed : ∀ j, Function.Surjective (q j)) (s : ∀ j, (R j)ˣ) :
    ∃ P : J × Bool → MvPolynomial T K,
      ∀ (L : Type) [Field L] [Algebra K L] (j : J) (ev : R j →ₐ[K] L)
        (z : T → L), (∀ i, ev (q j (X i)) = z i) →
        ∀ w : L, w = ev ↑(s j) ∨ w = ev ↑(s j)⁻¹ →
          ∃ a, w = aeval z (P a) := by
  choose p hp using fun j (r : R j) => closed j r
  refine ⟨fun a => p a.1 (if a.2 then ↑(s a.1) else ↑(s a.1)⁻¹),?_⟩
  intro L _ _ j ev z hz w hw
  have he : (ev.comp (q j)) = aeval z := by
    ext i
    simpa using hz i
  rw [← he]
  rcases hw with h|h
  · exact ⟨(j,true),by simpa only [AlgHom.comp_apply,hp,ite_true] using h⟩
  · exact ⟨(j,false),by simpa [hp] using h⟩

theorem row_bound (C : MvPolynomial Unit K) (P : J → MvPolynomial (I ⊕ D ⊕ D) K)
    (c b : ℝ) (hc : 0 ≤ c) (n m : ℕ)
    (ec : EvalCost (fun _ : Unit => C) L c n) (ep : EvalCost P L b m)
    (z : I → L) (hz : ∀ i, ‖z i‖ ≤ 1) (x y : D → L)
    (curve : ∀ i, y i ^ 2 = aeval (fun _ => x i) C)
    (s : Lˣ) (rep : ∀ w : L, w = ↑s ∨ w = ↑s⁻¹ →
      ∃ a, w = aeval (Sum.elim z (Sum.elim x y)) (P a))
    (t Y : Lˣ) (hy : Y = t * s) (B : ℝ) (ht : |log ‖(t : L)‖| ≤ B) :
    log (max 1 (max ‖(Y : L)‖ ‖(↑Y⁻¹ : L)‖)) ≤
      (B+b+m*c) + (m * (2*n+2)) * rowLambda x := by
  have hs := row_transition C P c b hc n m ec ep z hz x y curve s rep
  obtain ⟨h1,h2⟩ := dual_transition_norm Y t s hy ht hs
  rw [show B+b+m*c + (m * (2*n+2)) * rowLambda x =
    B + (b + m * (c + (2*n+2) * rowLambda x)) by ring]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  exact max_le (Real.one_le_exp (add_nonneg ((abs_nonneg _).trans ht)
    ((abs_nonneg _).trans hs))) (max_le h1 h2)

theorem row_loss_cofinite {V : Type} {B b c : V → ℝ}
    (hB : ∀ᶠ v in cofinite, B v = 0) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hc : ∀ᶠ v in cofinite, c v = 0) (m : ℕ) :
    ∀ᶠ v in cofinite, B v + b v + m * c v = 0 := by
  filter_upwards [hB,hb,hc] with v h1 h2 h3
  simp [h1,h2,h3]

end Q484.Height.MarkedUnit
