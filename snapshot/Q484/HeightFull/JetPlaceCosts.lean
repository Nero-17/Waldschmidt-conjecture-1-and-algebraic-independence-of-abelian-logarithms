import Q484.HeightFull.JetBaseValue
import Q484.MixedFull.MarkedRowBits
import Q484.Local.PlaceIndex

namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Mixed
open Q484.PositiveSection MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 3200000

variable {I F U Y : Type} [Fintype I] [Field F] [NumberField F] {n : ℕ}

theorem jetPlaceCosts (W : Fin n → I → MvPolynomial I F) (q : U → MvPolynomial I F)
    (J d e : ℕ) (H G A B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ i j m, (W i j).coeff m = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hA : 0 ≤ A)
    (x : Y → I → F) (arch : InfinitePlace F → Y → Prop) (good : FinitePlace F → Y → Prop)
    (ha : ∀ v y, arch v y → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp A)
    (g : FinitePlace F → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hc : ∀ s, coefficientCost s g (fun _ => 0) ≤ B)
    (hb : ∀ v y, good v y → ∀ i, v (x y i) ≤ Real.exp (g v))
    (a : U → Y → (Fin n → ℕ) → F)
    (eq : ∀ u y k, (∑ i, k i) ≤ J →
      a u y k = 0 ∨ eval (x y) (mixedJetPoly W q u k) = a u y k) :
    let M := zeroWordHeight I n J d e H G
    let D := d+J*e
    let L := Real.log (((D : ℝ)+1)^Fintype.card I)
    ∃ (f : FinitePlace F → ℝ) (r : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ r v) ∧
      (∀ s, coefficientCost s f r ≤ (M + (B+A)*D + L) / Real.log 2) ∧
      (∀ v, r v ≤ (max 0 M + A*D + L) / Real.log 2) ∧
      (∀ v u y, good v y → ∀ k, (∑ i,k i) ≤ J → v (a u y k) ≤ (2:ℝ)^(f v)) ∧
      (∀ v u y, arch v y → ∀ k, (∑ i,k i) ≤ J → ‖v.embedding (a u y k)‖ ≤ (2:ℝ)^(r v)) := by
  intro M D L
  let P := fun i : U × ↥(discIndices n J) => mixedJetPoly W q i.1 i.2.val
  obtain ⟨deg,env⟩ := mixedJetPoly_cost W q J d e H G hd he hq hw
  let family := fun y z => ∃ u k, (∑ i,k i) ≤ J ∧ a u y k = z
  have henv : jointEnvelope (K := F) (fun z => ∃ i m, (P i).coeff m = z) M := by
    apply env.mono _ le_rfl
    rintro z ⟨i,m,rfl⟩
    exact ⟨i.1,i.2,m,rfl⟩
  have repr : ∀ y z, family y z → z = 0 ∨ ∃ i, eval (x y) (P i) = z := by
    rintro y z ⟨u,k,hk,rfl⟩
    exact (eq u y k hk).imp_right fun h => ⟨(u,⟨k,(mem_discIndices _ _ _).mpr hk⟩),h⟩
  obtain ⟨r,f,hr,hf,cost,va,vf⟩ := zeroJointEval P D M A B (fun i => deg i.1 i.2)
    henv x arch (fun _ : Unit => good) hA ha (fun _ => ⟨g,hg,hc,hb⟩) family repr
  let R := max 0 M + A*D + L
  have hl : 0 ≤ L := Real.log_nonneg (one_le_pow₀ (by simp))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (le_max_left _ _)
    (mul_nonneg hA (Nat.cast_nonneg _))) hl
  have h2 := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  refine ⟨fun v => f () v / Real.log 2, fun v => min (r v) R / Real.log 2,
    fun v => div_nonneg (hf () v) h2, fun v => div_nonneg (le_min (hr v) hR) h2, ?_,
    fun v => div_le_div_of_nonneg_right (min_le_right _ _) h2, ?_, ?_⟩
  · intro s
    rw [costToBits s (f ()) (fun v => min (r v) R)]
    exact div_le_div_of_nonneg_right ((zeroCostMin (f ()) r R s).trans (cost () s)) h2
  · intro v u y hy k hk
    rw [← expToBits]
    exact vf () v y hy _ ⟨u,k,hk,rfl⟩
  · intro v u y hy k hk
    rw [← expToBits, Real.exp_monotone.map_min]
    refine le_min (va v y hy _ ⟨u,k,hk,rfl⟩) ?_
    rcases eq u y k hk with hz|hz
    · rw [hz,map_zero,norm_zero]
      exact (Real.exp_pos _).le
    · rw [← hz]
      exact mixedJetPoly_arch W q J d e H G hd he hpA hwA hG A hA v (x y) (ha v y hy) u k hk

#print axioms jetPlaceCosts
end Q484.HeightFull
