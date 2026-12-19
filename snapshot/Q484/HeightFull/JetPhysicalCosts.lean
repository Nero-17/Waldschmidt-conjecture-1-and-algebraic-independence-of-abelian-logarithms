import Q484.HeightFull.JetPlaceCosts
import Q484.HeightFull.JetReceiveValue
import Q484.Local.JointFiniteExact

namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Mixed
open Q484.PositiveSection MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 3200000

variable {I F U Y : Type} [Fintype I] [Field F] [NumberField F] {n : ℕ}

theorem jetPhysicalCosts {K : Type} [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (W : Fin n → I → MvPolynomial I F) (q : U → MvPolynomial I F)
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
      a u y k = 0 ∨ eval (x y) (mixedJetPoly W q u k) = a u y k)
    (B₀ B₁ : ℝ) (hB₁ : 0 ≤ B₁) (hH : 0 ≤ H)
    (hx : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, x y i = z) B₀)
    {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →+* L))
    (hs : ∀ v z, ‖σ v z‖ = ‖algebraMap F (receiveField F p place v) z‖)
    (hrq : ∀ v u m, ‖σ v ((q u).coeff m)‖ ≤ Real.exp H)
    (hrw : ∀ v i j m, ‖σ v ((W i j).coeff m)‖ ≤ Real.exp G)
    (hrx : ∀ v y, good (placeIndex F place v) y → ∀ i, ‖σ v (x y i)‖ ≤ Real.exp B₁) :
    let M := zeroWordHeight I n J d e H G
    let D := d+J*e
    let C := Real.log (((D : ℝ)+1)^Fintype.card I)
    let recv := (H + d*B₁ + J*(G + e*B₁ + Real.log p)) / Real.log 2
    (∀ y, jointEnvelope (K := F) (fun z => ∃ u k, (∑ i,k i) ≤ J ∧ a u y k = z)
      (M + B₀*D + C)) ∧
    ∃ (f : FinitePlace F → ℝ) (r : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ r v) ∧
      (∀ s, coefficientCost s f r ≤ (M + (B+A)*D + C) / Real.log 2 + recv) ∧
      (∀ v, r v ≤ (max 0 M + A*D + C) / Real.log 2) ∧
      (∀ v, f (placeIndex F place v) = receivingCost p recv (placeIndex F place v)) ∧
      (∀ v u y, good v y → ∀ k, (∑ i,k i) ≤ J → v (a u y k) ≤ (2:ℝ)^(f v)) ∧
      (∀ v u y, arch v y → ∀ k, (∑ i,k i) ≤ J → ‖v.embedding (a u y k)‖ ≤ (2:ℝ)^(r v)) := by
  intro M D C recv
  constructor
  · intro y
    obtain ⟨f,r,hf,hr,fin,inf,cost⟩ := mixedJetPoly_row W q J d e H G hd he hq hw (x y) B₀ (hx y)
    refine ⟨f,r,hf,hr,?_,?_,cost⟩
    · rintro v _ ⟨u,k,hk,rfl⟩
      rcases eq u y k hk with h|h
      · rw [h,map_zero]; exact (Real.exp_pos _).le
      exact fin v _ ⟨u,k,hk,h⟩
    · rintro v _ ⟨u,k,hk,rfl⟩
      rcases eq u y k hk with h|h
      · rw [h,map_zero,norm_zero]; exact (Real.exp_pos _).le
      exact inf v _ ⟨u,k,hk,h⟩
  obtain ⟨f,r,hf,hr,cost,cap,fin,inf⟩ :=
    jetPlaceCosts W q J d e H G A B hd he hq hw hpA hwA hG hA x arch good ha g hg hc hb a eq
  have hp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hrecv : 0 ≤ recv := by unfold recv; positivity
  let entry := fun y z => ∃ u k, (∑ i,k i) ≤ J ∧ a u y k = z
  have prim (w : ↥(receivingPlaces F place)) (y : Y) (hy : good w.val y)
      (z : F) (hz : entry y z) :
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w)) z‖ ≤ (2:ℝ)^recv := by
    obtain ⟨u,k,hk,rfl⟩ := hz
    rw [← hs]
    rcases eq u y k hk with h|h
    · rw [h,map_zero,norm_zero]; positivity
    rw [← h]
    let v := (receivingIndex F place).symm w
    have hv : placeIndex F place v = w.val := receivingIndex_val F place w
    unfold recv
    rw [← expToBits]
    exact jetReceiveValue p (σ v) W q (x y) J d e H G B₁ hH hG hB₁ hd he
      (hrq v) (hrw v) (hrx v y (hv.symm ▸ hy)) u k hk
  obtain ⟨pos,sum,all⟩ := jointFiniteExact place p (fun w => good w.val) good f r recv _
    hf hrecv cost entry prim (by
      rintro v _ y hy _ ⟨u,k,hk,rfl⟩
      exact fin v u y hy k hk)
  refine ⟨jointRate place p recv f,r,pos,hr,sum,cap,jointRate_receive place p recv f,?_,inf⟩
  intro v u y hy k hk
  exact all v y (by unfold jointGood; split <;> exact hy) _ ⟨u,k,hk,rfl⟩

#print axioms jetPhysicalCosts
end Q484.HeightFull
