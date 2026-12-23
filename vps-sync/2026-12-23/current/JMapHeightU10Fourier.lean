import Q484.Stopping.Blocks
namespace Q484.OneEquation
open Q484.Stopping

theorem u10Fourier {G C κ : Type} [Group G] [Fintype G] [DecidableEq C] {m : ℕ}
    (χ : C → G →* ℂˣ) (x : C → Fin m → ℂ) (hinj : Function.Injective χ)
    (labels : Finset κ) (label : C → Fin m → κ)
    (u : C → ℂ) (M A B R H : ℝ)
    (hχ : ∀ c g, ‖(χ c g : ℂ)‖ = 1)
    (hm : (m : ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hr : 1 + R ≤ Real.exp H) (ht : labels.card * B ≤ m * M)
    (hn : ∀ c a, ‖x c a‖ ≤ R) (hl : ∀ c a, label c a ∈ labels)
    (hu : ∀ c, 2 * Real.exp (-A) ≤ ‖u c‖)
    (hfreq : ∀ c a b, label c a = label c b → a ≠ b →
      ∃ d : ℤ, d ≠ 0 ∧ x c a - x c b = u c * d)
    (hmin : ∀ c i a, a ≠ i → Real.exp (-B) ≤ ‖x c i - x c a‖) :
    let J := fourierJet χ (fun c => jetBlock (x c))
    let L := fourierJetInv χ (fun c => jetBlockInverse (x c))
    L * J = 1 ∧
    (∀ c i g j, ‖J (g,i) (c,j)‖ ≤ Real.exp (m * H)) ∧
    (∀ c i g j, ‖L (c,i) (g,j)‖ ≤ Real.exp (m * (2 * M + A + H))) ∧
    ∀ c i, ∑ y : G × Fin m, ‖L (c,i) y‖ ≤
      (Fintype.card (G × Fin m) : ℝ) * Real.exp (m * (2 * M + A + H)) := by
  intro J L
  have hx (c : C) : Function.Injective (x c) := by
    intro i a h
    by_contra ne
    have hpos := (Real.exp_pos _).trans_le (hmin c i a (Ne.symm ne))
    rw [h, sub_self, norm_zero] at hpos
    exact lt_irrefl _ hpos
  have hi (c : C) (i : Fin m) (g : G) (j : Fin m) :
      ‖L (c,i) (g,j)‖ ≤ Real.exp (m * (2 * M + A + H)) :=
    blocks_inverse_entry χ x c g i j labels (label c) (u c) M A B R H (hχ c g)
      hm hM hA hB hR hH hr ht (hn c) (hl c) (hu c) (hfreq c) (hmin c i)
  refine ⟨blocks_left_inverse χ x hinj hx,?_,hi,?_⟩
  · intro c i g j
    exact blocks_forward_entry χ x c g i j H hH (hχ c g)
      ((hn c j).trans ((le_add_of_nonneg_left zero_le_one).trans hr))
  · intro c i
    have bound := Finset.sum_le_sum (s := Finset.univ)
      (fun y : G × Fin m => fun _ => hi c i y.1 y.2)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using bound
#print axioms u10Fourier
end Q484.OneEquation
