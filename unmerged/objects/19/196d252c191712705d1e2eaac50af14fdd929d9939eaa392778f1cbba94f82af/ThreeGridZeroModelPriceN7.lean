import Q484.MixedSlots.ThreeGridZeroHeightPriceN7
import Q484.HeightFull.ChosenSignedPointModel
import Q484.Division.IntegralNorm
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.MixedSlots IsDedekindDomain
open scoped NumberField
open Q484.Height Q484.Crystal Q484.Signed.Direct
open scoped PeriodPair
set_option maxRecDepth 6000
set_option maxHeartbeats 3600000 in
theorem threeGridZeroModelPriceN7 [DecidableEq ℂ] (periods : Finset PeriodPair) {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let n := r^(D+H*k)*(H.factorial*d^H*b)
      let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+R*((D:ℝ)+H)
      0 < n ∧ Real.log n ≤ Real.log b + cost ∧
      ∀ {K A S : Type} [Field K] [NumberField K] (j : F →+* K)
        (f : S → MvPolynomial (ι × Fin 3) K), (∀ s, (f s).totalDegree ≤ D) →
        (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
        ∀ (L : ℝ), 0 ≤ L →
        (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ L) →
        ∀ {κ : Type} [Field κ] [DecidableEq κ] [DecidableEq K] (N : ℕ), 0 < N →
    ∀ (D₀ : ι → WeierstrassCurve κ) (E₀ : ι → WeierstrassCurve K)
      (e₀ : ∀ i, killedBy N (E₀ i).toAffine.Point ≃+ killedBy N (D₀ i).toAffine.Point)
      (β₀ : ∀ i, (D₀ i).toAffine.Point → K)
      (z : A → ι × Fin 3 → K),
    (∀ i, JetModelSlopeLaw (D₀ i) (E₀ i) (e₀ i) (β₀ i)) →
    (∀ i, Nat.card {P : (D₀ i).toAffine.Point // N • P = 0} = N^2) →
    (∀ i (j : K →+* ℂ), ∃ L ∈ periods, ∃ π : ℂ →+ ((E₀ i).map j).toAffine.Point,
      (∀ u, π u = 0 ↔ u ∈ L.lattice) ∧
      (∀ u ∉ L.lattice,
        ℘[L] u = affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).b₂/12 ∧
        ℘'[L] u = 2*affineCoords ((E₀ i).map j).toAffine (π u) true +
          ((E₀ i).map j).a₁*affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).a₃) ∧
      Function.Surjective π) →
    (∀ y i, (∀ r, z y (i,r) = 0) ∨ ∃ T : (D₀ i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧
      let x := affineCoords (E₀ i).toAffine (jetLabelPoint (e₀ i) T) false
      let a := affineCoords (E₀ i).toAffine (jetLabelPoint (e₀ i) T) true
      ∀ r, z y (i,r) = ![x+(E₀ i).b₂/12,2*a+(E₀ i).a₁*x+(E₀ i).a₃,β₀ i T] r) →
    (∀ i, IsIntegral ℤ (E₀ i).a₁ ∧ IsIntegral ℤ (E₀ i).a₂ ∧ IsIntegral ℤ (E₀ i).a₃ ∧
      IsIntegral ℤ (E₀ i).a₄ ∧ IsIntegral ℤ (E₀ i).a₆) →
        let baseH := Real.log ((12*N^4:ℕ):ℝ) + Real.log (2*(bound*N)^3)
        let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
        let values := fun s y => eval (z y) (Q s)
        let deg := D+2*H
        let T := Real.log (b:ℝ) + L + 2*cost + 2*(deg:ℝ)*baseH
        ∀ (recv : Set (FinitePlace K)) (exc : FinitePlace K → Finset A),
        ∀ {E : FinitePlace K → Type} [∀ v, NormedField (E v)] [∀ v, IsUltrametricDist (E v)]
          (e : ∀ v, K →+* E v), (∀ v x, v x = ‖e v x‖) →
        ∀ [AddCommGroup A] [DecidableEq A] (sample : Finset A), sample.Nonempty →
        ∀ c₀ : ℕ, (∀ v ∉ recv, ∀ x : A,
          (sample.filter fun y => x+y ∈ exc v).card ≤ c₀) →
        ∃ weight : A → InfinitePlace K → ℝ,
        (∀ v ∉ recv, ∀ x : A, (sample.filter fun y => x+y ∈ exc v).card ≤ c₀) ∧
        (let rowDen := fun y => maximalDen (fun s => values s y)
        (∀ y, rowDen y ≠ ⊥) ∧ (∀ s y, IdealClears (rowDen y) (values s y)) ∧
        (∀ y v, 0 ≤ weight y v) ∧
        (∀ (v : InfinitePlace K) s y, ‖v.embedding (values s y)‖ ≤ Real.exp (weight y v)) ∧
        (∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (weight y) ≤ T) ∧
        ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ m : ℕ,
          rowDen y ≤ v.maximalIdeal.asIdeal ^ m →
          Ideal.span {(n : 𝓞 K)} * Ideal.span {((12*N^4:ℕ):𝓞 K)}^deg ≤ v.maximalIdeal.asIdeal ^ m) := by
  obtain ⟨bound,hbound,d,r,k,R,hd,hr,hR,h⟩ := threeGridZeroHeightPriceN7 periods c P W u
  refine ⟨bound,hbound,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm κ _ _ _ N hN D₀ E₀ e₀ β₀ z law card uniform labels integral baseH Q values deg T
  intro recv exc E _ _ e he _ _ sample hs c₀ count
  have all (y : A) (i : ι) (l : Fin 3) : IsIntegral ℤ (((12*N^4:ℕ):K)*z y (i,l)) := by
    rcases labels y i with hz | ⟨p,hp,np,hz⟩
    · rw [hz,mul_zero]
      exact isIntegral_zero
    obtain ⟨h1,h2,h3,h4,h6⟩ := integral i
    rw [hz]
    exact signed_point_integral_model (D₀ i) (E₀ i) (e₀ i) hN (card i) (β₀ i)
      (law i) h1 h2 h3 h4 h6 p hp np l
  refine hall (A:=A) j f hf hi L hL hm N hN D₀ E₀ e₀ β₀ z law card uniform labels
    (fun y i => ⟨all y i 0,all y i 1,all y i 2⟩) recv exc e he sample hs c₀ ?_
  intro v hv x
  refine ⟨count v hv x,?_⟩
  intro y _ _ i l
  have hl : ‖e v (((12*N^4:ℕ):K)*z (x+y) (i,l))‖ ≤ 1 :=
    Q484.Division.integral_norm_le_one (e v) (⟨_,all (x+y) i l⟩ : 𝓞 K)
  rw [map_mul,map_natCast] at hl
  push_cast at hl
  exact hl
#print axioms threeGridZeroModelPriceN7
end Q484.ChartPhysical
