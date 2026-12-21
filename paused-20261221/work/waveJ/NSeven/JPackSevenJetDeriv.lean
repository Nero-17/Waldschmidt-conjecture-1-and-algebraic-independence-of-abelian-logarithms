import JPackSevenInversePhase
namespace Q484.PackSeven
noncomputable section

def inverseSeries {d : ℕ} (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑' u, c u * inversePhase u x

theorem inverseSeries_deriv {d : ℕ} (c : (Fin d → ℤ) → ℂ) (i : Fin d)
    (hs : Summable (fun u => ‖c u‖))
    (hd : Summable (fun u => ‖frequency (u i) * c u‖))
    (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => inverseSeries c (Function.update x i s))
      (inverseSeries (fun u => frequency (u i) * c u) (Function.update x i t)) t := by
  let f := fun (u : Fin d → ℤ) (s : ℝ) => c u * inversePhase u (Function.update x i s)
  let g := fun (u : Fin d → ℤ) (s : ℝ) =>
    (frequency (u i) * c u) * inversePhase u (Function.update x i s)
  have h0 : Summable (fun u => f u 0) := by
    apply Summable.of_norm
    simpa only [f, norm_mul, inversePhase_unit, mul_one] using hs
  have hf : ∀ u s, HasDerivAt (f u) (g u s) s := fun u s => inversePhase_deriv u x i (c u) s
  have hg : ∀ u s, ‖g u s‖ ≤ ‖frequency (u i) * c u‖ := by
    intro u s
    simp only [g, norm_mul, inversePhase_unit, mul_one, le_refl]
  exact hasDerivAt_tsum hd hf hg h0 t

def coordJet {d : ℕ} (F : (Fin d → ℝ) → ℂ) :
    (k : ℕ) → (Fin k → Fin d) → (Fin d → ℝ) → ℂ
  | 0, _, x => F x
  | k+1, i, x => deriv (fun s => coordJet F k (fun a => i a.succ)
      (Function.update x (i 0) s)) (x (i 0))

theorem inverseSeries_jet {d J : ℕ} (c : (Fin d → ℤ) → ℂ)
    (hs : ∀ k ≤ J, ∀ i : Fin k → Fin d, Summable (fun u => ‖jetCoeff c i u‖))
    (k : ℕ) (hk : k ≤ J) (i : Fin k → Fin d) (x : Fin d → ℝ) :
    coordJet (inverseSeries c) k i x = inverseSeries (jetCoeff c i) x := by
  induction k generalizing x with
  | zero =>
    have h : jetCoeff c i = c := by funext u; simp [jetCoeff]
    rw [h]
    rfl
  | succ k ih =>
    let j : Fin k → Fin d := fun a => i a.succ
    have hk' : k ≤ J := Nat.le_of_succ_le hk
    have he : jetCoeff c i = fun u => frequency (u (i 0)) * jetCoeff c j u := by
      funext u
      exact jetCoeff_succ c i u
    have hd := hs (k+1) hk i
    rw [he] at hd
    have h := (inverseSeries_deriv (jetCoeff c j) (i 0) (hs k hk' j) hd x (x (i 0))).deriv
    rw [Function.update_eq_self] at h
    rw [coordJet, he]
    have hfun : coordJet (inverseSeries c) k (fun a => i a.succ) = inverseSeries (jetCoeff c j) := funext (ih hk' j)
    rw [hfun]
    exact h

end
end Q484.PackSeven
