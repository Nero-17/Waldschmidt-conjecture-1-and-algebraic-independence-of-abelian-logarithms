import Q484.SingleCrystal.ChainShiftJetGeometry
import Q484.HeightFull.JetPlaceCosts
import Q484.HeightFull.JetAtPoint
namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Mixed
open Q484.PositiveSection Q484.MovingCompare Q484.Smooth MvPolynomial Finset
open scoped Classical NumberField
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {I F U Y : Type} [Fintype I] [Field F] [NumberField F] {n : ℕ}
    [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
theorem chainShiftJetBounds (W : Fin n → I → MvPolynomial I F) (q : U → MvPolynomial I F)
    (J d e : ℕ) (H G A B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ i j m, (W i j).coeff m = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hA : 0 ≤ A)
    (x : Y → I → F) {c : ℕ} {R H₀ : ℝ} (geo : ChainShiftJetGeometry c R A B H₀ x)
    (a : U → Y → (Fin n → ℕ) → F)
    (eq : ∀ u y k, (∑ i, k i) ≤ J →
      a u y k = 0 ∨ eval (x y) (mixedJetPoly W q u k) = a u y k) :
    letI := geo.fj
    letI := geo.dj
    letI := geo.ga
    letI := geo.fa
    letI := geo.da
    letI := geo.fp
    letI := geo.np
    letI := geo.dp
    let M := zeroWordHeight I n J d e H G
    let D := d+J*e
    let L := Real.log (((D : ℝ)+1)^Fintype.card I)
    let incidence := (powersetCard (geo.g+1) (univ : Finset geo.P)).biUnion
      (fun K => incidenceSamples K (productLoci (geo.loci K)))
    let S := {f : geo.P → geo.J → geo.A // f ∉ incidence ∧ Function.Injective f}
    let family := fun y z => ∃ u k, (∑ i,k i) ≤ J ∧ a u y k = z
    (∀ y, jointEnvelope (family y) (M + H₀*D + L)) ∧
    ∃ (f : S → FinitePlace F → ℝ) (r : InfinitePlace F → ℝ),
      (∀ t v, 0 ≤ f t v) ∧ (∀ v, 0 ≤ r v) ∧
      (∀ t s, coefficientCost s (f t) r ≤ (M + (B+A)*D + L) / Real.log 2) ∧
      (∀ v, r v ≤ (max 0 M + A*D + L) / Real.log 2) ∧
      (∀ t v y, geo.good t.val v y → ∀ z, family y z → v z ≤ (2:ℝ)^(f t v)) ∧
      (∀ v y, geo.arch v y → ∀ z, family y z → ‖v.embedding z‖ ≤ (2:ℝ)^(r v)) := by
  letI := geo.fj
  letI := geo.dj
  letI := geo.ga
  letI := geo.fa
  letI := geo.da
  letI := geo.fp
  letI := geo.np
  letI := geo.dp
  intro M D L incidence S family
  constructor
  · intro y
    obtain ⟨f,r,hf,hr,fin,inf,cost⟩ := mixedJetPoly_row W q J d e H G hd he hq hw (x y) H₀ (geo.row y)
    refine ⟨f,r,hf,hr,?_,?_,cost⟩
    · rintro v _ ⟨u,k,hk,rfl⟩
      rcases eq u y k hk with h|h
      · rw [h,map_zero]; exact (Real.exp_pos _).le
      exact fin v _ ⟨u,k,hk,h⟩
    · rintro v _ ⟨u,k,hk,rfl⟩
      rcases eq u y k hk with h|h
      · rw [h,map_zero,norm_zero]; exact (Real.exp_pos _).le
      exact inf v _ ⟨u,k,hk,h⟩
  let P := fun i : U × ↥(discIndices n J) => mixedJetPoly W q i.1 i.2.val
  obtain ⟨deg,env⟩ := mixedJetPoly_cost W q J d e H G hd he hq hw
  have henv : jointEnvelope (K := F) (fun z => ∃ i m, (P i).coeff m = z) M := by
    apply env.mono _ le_rfl
    rintro z ⟨i,m,rfl⟩
    exact ⟨i.1,i.2,m,rfl⟩
  have repr : ∀ y z, family y z → z = 0 ∨ ∃ i, eval (x y) (P i) = z := by
    rintro y z ⟨u,k,hk,rfl⟩
    exact (eq u y k hk).imp_right fun h => ⟨(u,⟨k,(mem_discIndices _ _ _).mpr hk⟩),h⟩
  obtain ⟨r,f,hr,hf,cost,va,vf⟩ := zeroJointEval P D M A B (fun i => deg i.1 i.2)
    henv x geo.arch (fun t : S => geo.good t.val) hA geo.archBound (fun t => geo.finBound _ t.property.1 t.property.2) family repr
  let R := max 0 M + A*D + L
  have hl : 0 ≤ L := Real.log_nonneg (one_le_pow₀ (by simp))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (le_max_left _ _)
    (mul_nonneg hA (Nat.cast_nonneg _))) hl
  have h2 := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  refine ⟨fun t v => f t v / Real.log 2, fun v => min (r v) R / Real.log 2,
    fun v => div_nonneg (hf t v) h2, fun v => div_nonneg (le_min (hr v) hR) h2, ?_,
    fun v => div_le_div_of_nonneg_right (min_le_right _ _) h2, ?_, ?_⟩
  · intro t s
    rw [costToBits s (f t) (fun v => min (r v) R)]
    exact div_le_div_of_nonneg_right ((zeroCostMin (f t) r R s).trans (cost t s)) h2
  · intro t v y hy z hz
    rw [← expToBits]
    exact vf t v y hy _ ⟨u,k,hk,rfl⟩
  · rintro v y hy _ ⟨u,k,hk,rfl⟩
    rw [← expToBits, Real.exp_monotone.map_min]
    refine le_min (va v y hy _ ⟨u,k,hk,rfl⟩) ?_
    rcases eq u y k hk with hz|hz
    · rw [hz,map_zero,norm_zero]
      exact (Real.exp_pos _).le
    · rw [← hz]
      exact mixedJetPoly_arch W q J d e H G hd he hpA hwA hG A hA v (x y) (geo.archBound v y hy) u k hk

#print axioms chainShiftJetBounds
end Q484.HeightFull
