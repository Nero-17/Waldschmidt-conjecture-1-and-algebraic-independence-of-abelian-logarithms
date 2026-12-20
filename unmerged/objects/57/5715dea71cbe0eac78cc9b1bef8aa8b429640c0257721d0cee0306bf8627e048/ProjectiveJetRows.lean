import Q484.HeightFull.JetProjectiveCosts
import Q484.HeightFull.JetPhysicalCosts

namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Mixed
open Q484.PositiveSection MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 3200000

variable {T P F U Y : Type} [Fintype T] [Fintype P] [Field F] [NumberField F] {n : ℕ}

theorem projectiveJetRows {K : Type} [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (denom : T → P) (point : Y → T → P → F)
    (W₀ : Fin n → T × P → MvPolynomial (T × P) K) (q₀ : U → MvPolynomial (T × P) K)
    (J d e : ℕ) (H G A B : ℝ) :
    let W := fun i j => MvPolynomial.map (algebraMap K F) (W₀ i j)
    let q := fun u => MvPolynomial.map (algebraMap K F) (q₀ u)
    let a := fun u y k => jetAtPoint denom W₀ q₀ (point y) u k
    let x := fun y (j : T × P) => point y j.1 j.2 / point y j.1 (denom j.1)
    ∀ (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ i j m, (W i j).coeff m = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hA : 0 ≤ A)
    (badF : FinitePlace F → Finset Y) (badF' : InfinitePlace F → Finset Y) (pure : Finset Y)
    (ha : ∀ v y, y ∉ badF' v → y ∉ pure → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp A)
    (g : FinitePlace F → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hc : ∀ s, coefficientCost s g (fun _ => 0) ≤ B)
    (hb : ∀ v y, y ∉ badF v → y ∉ pure → ∀ i, v (x y i) ≤ Real.exp (g v))
    (B₀ B₁ : ℝ) (hB₁ : 0 ≤ B₁) (hH : 0 ≤ H)
    (hx : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, x y i = z) B₀)
    {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →+* L))
    (hs : ∀ v z, ‖σ v z‖ = ‖algebraMap F (receiveField F p place v) z‖)
    (hrq : ∀ v u m, ‖σ v ((q u).coeff m)‖ ≤ Real.exp H)
    (hrw : ∀ v i j m, ‖σ v ((W i j).coeff m)‖ ≤ Real.exp G)
    (hrx : ∀ v y, y ∉ badF (placeIndex F place v) → y ∉ pure → ∀ i, ‖σ v (x y i)‖ ≤ Real.exp B₁),
    let M := zeroWordHeight (T × P) n J d e H G
    let D := d+J*e
    let C := Real.log (((D : ℝ)+1)^Fintype.card (T × P))
    let recv := (H + d*B₁ + J*(G + e*B₁ + Real.log p)) / Real.log 2
    (∀ y, jointEnvelope (K := F) (fun z => ∃ u k, (∑ i,k i) ≤ J ∧ a u y k = z)
      (M + B₀*D + C)) ∧
    ∃ (f : FinitePlace F → ℝ) (r : InfinitePlace F → ℝ),
      (∀ v u y, y ∉ badF v → y ∉ pure → ∀ k, (∑ i,k i) ≤ J → v (a u y k) ≤ (2:ℝ)^(f v)) ∧
      (∀ v u y, y ∉ badF' v → y ∉ pure → ∀ k, (∑ i,k i) ≤ J → ‖v.embedding (a u y k)‖ ≤ (2:ℝ)^(r v)) ∧
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ r v) ∧
      (∀ s, coefficientCost s f r ≤ (M + (B+A)*D + C) / Real.log 2 + recv) ∧
      (∀ v : ↥(primesOverFinset place (𝓞 F)), f (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost p recv (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      (∀ v, r v ≤ (max 0 M + A*D + C) / Real.log 2) := by
  intro W q a x hd he hq hw hpA hwA hG hA badF badF' pure ha g hg hc hb B₀ B₁ hB₁ hH hx
  intro L _ _ _ σ hs hrq hrw hrx M D C recv
  obtain ⟨hrow,f,r,hf,hr,budget,cap,rate,fin,inf⟩ :=
    jetProjectiveCosts p place denom point W₀ q₀ J d e H G A B hd he hq hw hpA hwA hG hA
      (fun v y => y ∉ badF' v ∧ y ∉ pure) (fun v y => y ∉ badF v ∧ y ∉ pure)
      (fun v y h => ha v y h.1 h.2) g hg hc (fun v y h => hb v y h.1 h.2)
      B₀ B₁ hB₁ hH hx σ hs hrq hrw (fun v y h => hrx v y h.1 h.2)
  exact ⟨hrow,f,r,fun v u y h hy => fin v u y ⟨h,hy⟩,
    fun v u y h hy => inf v u y ⟨h,hy⟩,hf,hr,budget,fun v => (rate v).le,cap⟩

#print axioms projectiveJetRows
end Q484.HeightFull
