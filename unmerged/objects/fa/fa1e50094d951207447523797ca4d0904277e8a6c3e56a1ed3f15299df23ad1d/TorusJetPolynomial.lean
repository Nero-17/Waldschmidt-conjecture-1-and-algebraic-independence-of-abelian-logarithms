import Q484.MixedFull.TorusJet
import Q484.Mixed.CharacterLayer
import Q484.HeightGrid.JetTail

namespace Q484.Mixed
open MvPolynomial NormedSpace Q484.HeightGrid
noncomputable section
variable {F L I T : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}

def torusJetPolynomial (I : Type) [Fintype I] (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ)
    (W : Fin d → MvPolynomial (I ⊕ T) F) (k : Fin d → ℕ) (cut : ℕ) :=
  jetCut (characterLayer I j N ζ a) cut *
    ∏ i, (W i ^ k i * C (((k i).factorial : F)⁻¹))

theorem torusJetPolynomial_degree (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ)
    (W : Fin d → MvPolynomial (I ⊕ T) F) (k : Fin d → ℕ) (cut : ℕ)
    {J D : ℕ} (hk : (∑ i, k i) ≤ J) (hd : ∀ i, (W i).totalDegree ≤ D) :
    (torusJetPolynomial I j N ζ a W k cut).totalDegree ≤ cut + J * D := by
  unfold torusJetPolynomial
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · exact jetCut_degree _ cut 0 (fun h _ => characterLayer_degree j N ζ a h)
  · refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (Nat.mul_le_mul_right D hk))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hd i))

variable [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]

set_option maxHeartbeats 1500000 in
theorem torusJetPolynomial_close (σ : F →+* L) {p N : ℕ} (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (u : T → L)
    (hu : ∀ i, ‖u i‖ ≤ r / 2) (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (y : T → Fˣ)
    (hy : ∀ i, σ (y i : F) = exp (((j : L) / (N : L)) * u i) * σ (ζ i : F))
    (w : Fin d → F) (W : Fin d → MvPolynomial (I ⊕ T) F)
    (k : Fin d → ℕ) (cut : ℕ) {B : ℝ}
    (hb : ‖∏ i, ((σ (w i)) ^ k i / ((k i).factorial : L))‖ ≤ B) :
    let φ := (eval (Sum.elim v u)).comp (MvPolynomial.map σ)
    (∀ i, φ (W i) = σ (w i)) →
    ‖σ (torusJet y a w k) - φ (torusJetPolynomial I j N ζ a W k cut)‖ ≤
      B * (1/2:ℝ)^(cut+1) ∧ ‖σ (torusJet y a w k)‖ ≤ B := by
  intro φ hw
  obtain ⟨hs, hg⟩ := characterLayer_series σ hp hsmall hr hr1 hrp v u hu a hN j ζ hζ
  obtain ⟨he, hz⟩ := jetCut_error (fun x y => IsUltrametricDist.norm_add_le_max x y)
    (characterLayer I j N ζ a) φ cut 1 (1/2) zero_le_one (by norm_num) (by norm_num)
    (fun h => by simpa only [one_mul] using hg h) _ hs
  have hc (x : F) : φ (C x) = σ x := by simp [φ]
  simp only [one_mul] at he
  have hw' (i : Fin d) : φ (W i ^ k i * C (((k i).factorial : F)⁻¹)) =
      (σ (w i)) ^ k i / ((k i).factorial : L) := by
    rw [map_mul, map_pow, hw, hc, map_inv₀, map_natCast, div_eq_mul_inv]
  unfold torusJetPolynomial
  rw [map_mul φ, map_prod φ]
  simp only [torusJet, map_mul σ, map_prod σ, map_zpow₀, map_div₀,
    map_pow σ, map_natCast, hy, hw']
  rw [← sub_mul, norm_mul, norm_mul]
  exact ⟨(mul_le_mul he hb (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _),
    (mul_le_mul hz hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩

end
end Q484.Mixed
