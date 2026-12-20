import Q484.MixedSlots.ThreeGridMarkedHeightN7
import Q484.MixedSlots.ThreeGridPointCostN6
import Q484.Local.EnvelopeIdeal
import Q484.MixedSlots.ThreeGridZeroSamplePriceN7
import Q484.MixedSlots.ThreeGridMovingJointNormN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.MixedSlots IsDedekindDomain
open scoped NumberField
open Q484.Height Q484.Crystal Q484.Signed.Direct
open scoped PeriodPair
set_option maxRecDepth 6000
set_option maxHeartbeats 3600000 in
theorem threeGridZeroHeightPriceN7 [DecidableEq ℂ] (periods : Finset PeriodPair) {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
    (∀ y i, IsIntegral ℤ (((12*N^4:ℕ):K)*z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4:ℕ):K)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):K)*z y (i,2))) →
        let baseH := Real.log ((12*N^4:ℕ):ℝ) + Real.log (2*(bound*N)^3)
        let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
        let values := fun s y => eval (z y) (Q s)
        let deg := D+2*H
        let T := Real.log (b:ℝ) + L + 2*cost + 2*(deg:ℝ)*baseH
        ∀ (recv : Set (FinitePlace K)) (exc : FinitePlace K → Finset A),
        ∀ {E : FinitePlace K → Type} [∀ v, NormedField (E v)]
          (e : ∀ v, K →+* E v), (∀ v x, v x = ‖e v x‖) →
        ∀ [AddCommGroup A] [DecidableEq A] (sample : Finset A), sample.Nonempty →
        ∀ c₀ : ℕ, (∀ v ∉ recv, ∀ x : A,
          (sample.filter fun y => x+y ∈ exc v).card ≤ c₀ ∧
          ∀ y ∈ sample, x+y ∉ exc v → ∀ i, ∀ l : Fin 3,
            ‖12*(N:E v)^4*e v (z (x+y) (i,l))‖ ≤ 1) →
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
  obtain ⟨bound,hbound,hpoint⟩ := threeGridPointCostN6 periods
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridMarkedHeightN7 c P W u
  refine ⟨bound,hbound,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm κ _ _ _ N hN D₀ E₀ e₀ β₀ z law card uniform labels integral baseH Q values deg T
  let rotated := fun (y : A) (i : ι × Fin 3) => z y (i.1,(![2,0,1] : Fin 3 → Fin 3) i.2)
  have hfamily : jointEnvelope (fun t => ∃ y i, rotated y i = t) baseH := by
    refine (hpoint N hN D₀ E₀ e₀ β₀ rotated law card uniform ?_ ?_).2
    · intro y i
      rcases labels y i with hzero | ⟨p,hp,hne,hl⟩
      · exact Or.inl (fun r => hzero _)
      · right
        refine ⟨p,hp,hne,?_⟩
        intro x a r
        fin_cases r
        · exact hl 2
        · exact hl 0
        · exact hl 1
    · intro y i
      exact ⟨(integral y i).2.2,(integral y i).1,(integral y i).2.1⟩
  have mem (y : A) (i : ι × Fin 3) : ∃ a j, rotated a j = z y i := by
    rcases i with ⟨i,r⟩
    fin_cases r
    · exact ⟨y,(i,1),rfl⟩
    · exact ⟨y,(i,2),rfl⟩
    · exact ⟨y,(i,0),rfl⟩
  have hx (y : A) : jointEnvelope (K:=K) (fun x => ∃ i, z y i = x) baseH := by
    obtain ⟨fin,arch,hf₀,ha₀,hfin,harch,hcost⟩ := hfamily
    refine ⟨fin,arch,hf₀,ha₀,?_,?_,hcost⟩
    · rintro v x ⟨i,rfl⟩
      exact hfin v _ (mem y i)
    · rintro v x ⟨i,rfl⟩
      exact harch v _ (mem y i)
  exact hall (A:=A) j f hf hi L hL hm z baseH hx N
#print axioms threeGridZeroHeightPriceN7
end Q484.ChartPhysical

