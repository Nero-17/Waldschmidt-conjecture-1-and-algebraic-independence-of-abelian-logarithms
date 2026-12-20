import Q484.MixedFull.MarkedTorusClose
import Q484.MixedFull.MarkedExpCancel
import Q484.MixedFull.MarkedTorusRaw
import Q484.MixedFull.TorusJetWeight

namespace Q484.Mixed
open MvPolynomial NormedSpace Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 3000000
variable {F L I T : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]

theorem correctedTorusClose (σ : F →+* L) {p N : ℕ} (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (u : T → L)
    (hu : ∀ i, ‖u i‖ ≤ r / 2) (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (y : T → Fˣ)
    (hy : ∀ i, σ (y i : F) = exp (((j : L) / (N : L)) * u i) * σ (ζ i : F))
    (t : Fin d) (w : Fin d → F) (W : Fin d → MvPolynomial (I ⊕ T) F)
    (k : Fin d → ℕ) {J cut : ℕ} (hk : (∑ i, k i) ≤ J) (hc : J ≤ cut)
    {B : ℝ} (hB : 1 ≤ B) :
    let φ := (eval (Sum.elim v u)).comp (MvPolynomial.map σ)
    let l := ∑ i, (a i : L) * u i
    (∀ i, φ (W i) = σ (w i) - (if i = t then l else 0)) →
    (∀ i, ‖φ (W i)‖ ≤ B * r) →
    ‖σ (torusJet y a w k) - φ (correctedTorusJet I j N ζ a t W cut k)‖ ≤
      (1/2:ℝ)^(cut+1) * B^J := by
  intro φ l hW hw
  let c := ∏ i, σ (y i : F) ^ a i
  let b := fun i => σ (w i) - (if i = t then l else 0)
  let q := fun m : Fin d → ℕ => ∏ i, b i ^ m i / ((m i).factorial : L)
  have he : σ (torusJet y a w k) = jetConvolution (fun i => c * markedExpJet t l i) q k := by
    have hs : jetConvolution (markedExpJet t l) q k =
        ∏ i, (σ (w i)) ^ k i / ((k i).factorial : L) :=
      congrFun (markedExpCancel t l (fun i => σ (w i))) k
    simp only [torusJet, map_mul, map_prod, map_zpow₀, map_div₀, map_pow, map_natCast]
    rw [← hs]
    simp only [c, jetConvolution, Finset.mul_sum, mul_assoc]
  rw [he]
  have hc₀ (x : F) : φ (C x) = σ x := by simp [φ]
  have hq (m : Fin d → ℕ) :
      φ (∏ i, (W i ^ m i * C (((m i).factorial : F)⁻¹))) = q m := by
    simp only [map_prod, map_mul, map_pow, hW, hc₀, map_inv₀, map_natCast, q, b, div_eq_mul_inv]
  have hle (m : Fin d → ℕ) (hm : m ≤ k) : (∑ i, m i) ≤ J :=
    (Finset.sum_le_sum fun i _ => hm i).trans hk
  have hbound (m : Fin d → ℕ) (hm : m ≤ k) : ‖q m‖ ≤ B^J :=
    torusJetWeight_bound hp hsmall hr hr1 hrp hB b (fun i => by rw [← show φ (W i) = b i from hW i]; exact hw i) m (hle m hm)
  have hmain (m : Fin d → ℕ) (hm : m ≤ k) :=
    markedTorusClose σ hp hsmall hr hr1 hrp v u hu a hN j ζ hζ y hy t m cut
  unfold correctedTorusJet
  simp only [jetConvolution, map_sum, map_mul, hq, ← Finset.sum_sub_distrib]
  have hb : 0 ≤ B := zero_le_one.trans hB
  suffices ∀ s : Finset (Fin d → ℕ), s ⊆ Finset.Iic k →
      ‖∑ i ∈ s, (c * markedExpJet t l (k-i) * q i -
        φ (if (k-i) t ≤ cut then markedTorusPolynomial I j N ζ a t (k-i) cut else 0) * q i)‖ ≤
        (1/2:ℝ)^(cut+1) * B^J from this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro; simp; positivity
  | @insert i s hi ih =>
    intro hs
    rw [Finset.sum_insert hi]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
      (ih (fun x hx => hs (Finset.mem_insert_of_mem hx))))
    have hm : k-i ≤ k := fun n => Nat.sub_le _ _
    have ht : (k-i) t ≤ cut := (Finset.single_le_sum (f := k-i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans ((hle _ hm).trans hc)
    rw [if_pos ht, ← sub_mul, norm_mul]
    exact mul_le_mul (hmain _ hm).1 (hbound i (Finset.mem_Iic.mp (hs (Finset.mem_insert_self _ _))))
      (norm_nonneg _) (by positivity)
#print axioms correctedTorusClose
end Q484.Mixed
