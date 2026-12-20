import Q484.NodeVary.Stopping

namespace Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Q484.Scales Q484.Stopping
open Q484.Main Q484.Criterion Module MvPolynomial
open scoped Classical

/-- The same stopped equations and sampling subgroup work for arbitrary
finite orbit words and at the actual index used by the comparison theorem. -/
theorem eq4_stopped_orbit {κ θ : Type} [Fintype κ] [DecidableEq κ]
    [Fintype θ] [DecidableEq θ]
    {T : Matrix κ κ (MvPolynomial θ ℚ)} {h : κ → ℂ}
    {k p n D m : ℕ} {F : Set ((Fin k → κ) → ℤ)}
    (stop : StoppedAt T h k p n D m F) (hn : 16 ≤ n) :
    Metric.infDist (fun x : Fin k → κ => ∏ i, h (x i))
      (equationSpace ℂ F : Set _) ≤ ((2 : ℝ)^(m^4))⁻¹ ∧
    (∀ (xs : List (θ → ℂ)) (v : (Fin k → κ) → ℂ), v ∈ equationSpace ℂ F →
      xs.foldl (fun w x =>
        (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) x))).mulVec w) v ∈
          equationSpace ℂ F) ∧
    ∃ S : AddSubgroup ((Fin k → κ) → ZMod (m^k)), S.index = m ∧
      (∀ [NeZero (m^k)] [Fintype S], sampledBounds (fun x => ∏ i, h (x i)) m k (m^k) S) ∧
      ∀ (γ : CoordinateAut (Fin k → κ) (m^k)) (U : Submodule ℚ ((Fin k → κ) → ℚ)),
        (S.map γ.toAddEquiv.toAddMonoidHom ⊔
          (rationalLattice U).toAddSubgroup.map (reduceIntegral (m^k))).index < D →
        finrank ℚ (equationSpace ℚ F) ≤ finrank ℚ U := by
  obtain ⟨_, hm, _, hdist, _, hstable, S, hS, hb, hindex⟩ := stop
  refine ⟨hdist.trans ?_, ?_, S, hS, hb, ?_⟩
  · have he : m^4 ≤ n^5 := calc
      m^4 ≤ (2*n)^4 := Nat.pow_le_pow_left hm _
      _ = 16 * n^4 := by ring
      _ ≤ n * n^4 := Nat.mul_le_mul_right _ hn
      _ = n^5 := by ring
    exact one_div_le_one_div_of_le (by positivity : 0 < (2 : ℝ)^(m^4))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) |>
      (fun hle => by simpa only [one_div] using hle)
  · intro xs
    induction xs with
    | nil => exact fun _ hv => hv
    | cons x xs ih =>
      intro v hv
      exact ih _ (hstable v hv x)
  · intro γ U hsmall
    exact le_of_not_gt (fun hlt => (not_lt_of_ge (hindex γ U hlt)) hsmall)

end Q484.NodeVary
