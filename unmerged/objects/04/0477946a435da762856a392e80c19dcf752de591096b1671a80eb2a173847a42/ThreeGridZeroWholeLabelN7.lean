import Q484.MixedSlots.ThreeGridZeroWholePriceN7
import Q484.CrystalFull.JetModelSlopePeriod
import Q484.HeightFull.ChosenSignedPointModel
import Q484.Division.IntegralNorm
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open IsDedekindDomain
open scoped NumberField
open Q484.Height Q484.Crystal Q484.Signed.Direct
open scoped PeriodPair
set_option maxRecDepth 6000
set_option maxHeartbeats 3600000 in
theorem threeGridZeroWholeLabelN7 [DecidableEq ℂ] (periods : Finset PeriodPair) {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
      (e₀ : ∀ i, killedBy N (E₀ i).toAffine.Point ≃+ killedBy N (D₀ i).toAffine.Point),

    (∀ i, Nat.card {P : (D₀ i).toAffine.Point // N • P = 0} = N^2) →
    (∀ i (j : K →+* ℂ), ∃ L ∈ periods, ∃ π : ℂ →+ ((E₀ i).map j).toAffine.Point,
      (∀ u, π u = 0 ↔ u ∈ L.lattice) ∧
      (∀ u ∉ L.lattice,
        ℘[L] u = affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).b₂/12 ∧
        ℘'[L] u = 2*affineCoords ((E₀ i).map j).toAffine (π u) true +
          ((E₀ i).map j).a₁*affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).a₃) ∧
      Function.Surjective π) →
    (∀ i, IsIntegral ℤ (E₀ i).a₁ ∧ IsIntegral ℤ (E₀ i).a₂ ∧ IsIntegral ℤ (E₀ i).a₃ ∧
      IsIntegral ℤ (E₀ i).a₄ ∧ IsIntegral ℤ (E₀ i).a₆) →
    ∃ β₀ : ∀ i, (D₀ i).toAffine.Point → K,
    (∀ i, JetModelSlopeLaw (D₀ i) (E₀ i) (e₀ i) (β₀ i)) ∧
    ∀ (points : A → ∀ i, (D₀ i).toAffine.Point), (∀ y i, N • points y i = 0) →
    let z := fun (y : A) (a : ι × Fin 3) =>
          if points y a.1 = 0 then (0 : K) else
          let p := jetLabelPoint (e₀ a.1) (points y a.1)
          let x := affineCoords (E₀ a.1).toAffine p false
          let v := affineCoords (E₀ a.1).toAffine p true
          ![x + (E₀ a.1).b₂/12, 2*v + (E₀ a.1).a₁*x + (E₀ a.1).a₃,
            β₀ a.1 (points y a.1)] a.2
    let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
    let values := fun s y => eval (z y) (Q s)
    let B := Real.exp (L+cost)
    let deg := D+2*H
    let M := 2*(bound*N)^3
    (∀ s y, IdealClears (Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}) (values s y)) ∧
    (∀ (φ : K →+* ℂ) s y, ‖φ (values s y)‖ ≤ B*M^deg) ∧
    jointEnvelope (fun x => ∃ y s, values s y = x)
      (Real.log ((n*(12*N^4)^deg : ℕ):ℝ) + Real.log (max 1 (B*M^deg))) := by
  obtain ⟨bound,hbound,hpoint⟩ := threeGridIntegralCostN6 periods
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridTransportCostN7 c P W u
  refine ⟨bound,hbound,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm κ _ _ _ N hN D₀ E₀ e₀ card uniform integral
  let φ : K →+* ℂ :=
    (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  have chooseB (i : ι) : ∃ β : (D₀ i).toAffine.Point → K,
      JetModelSlopeLaw (D₀ i) (E₀ i) (e₀ i) β := by
    obtain ⟨p,_,π,ker,coord,surj⟩ := uniform i φ
    exact jetModelSlope_periodPair (D₀ i) (E₀ i) (e₀ i) hN (card i) φ p π ker coord surj
  choose β₀ law using chooseB
  refine ⟨β₀, law, ?_⟩
  intro points ht z
  have labels : (∀ y i, (∀ r, z y (i,r) = 0) ∨ ∃ T : (D₀ i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧
      let x := affineCoords (E₀ i).toAffine (jetLabelPoint (e₀ i) T) false
      let a := affineCoords (E₀ i).toAffine (jetLabelPoint (e₀ i) T) true
      ∀ r, z y (i,r) = ![x+(E₀ i).b₂/12,2*a+(E₀ i).a₁*x+(E₀ i).a₃,β₀ i T] r) := by
    intro y i
    by_cases hzero : points y i = 0
    · left
      intro l
      simp only [z, hzero, if_true]
    · right
      refine ⟨points y i, ht y i, hzero, ?_⟩
      intro x a l
      simp only [z, if_neg hzero, x, a]
  intro Q values B deg M
  let rotated := fun (y : A) (i : ι × Fin 3) => z y (i.1,(![2,0,1] : Fin 3 → Fin 3) i.2)
  have hlabels : ∀ y i, (∀ r, rotated y (i,r) = 0) ∨ ∃ T : (D₀ i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧
      let x := affineCoords (E₀ i).toAffine (jetLabelPoint (e₀ i) T) false
      let a := affineCoords (E₀ i).toAffine (jetLabelPoint (e₀ i) T) true
      ∀ r, rotated y (i,r) = ![β₀ i T,x+(E₀ i).b₂/12,2*a+(E₀ i).a₁*x+(E₀ i).a₃] r := by
    intro y i
    rcases labels y i with hzero | ⟨p,hp,hne,hl⟩
    · exact Or.inl (fun r => hzero _)
    · right
      refine ⟨p,hp,hne,?_⟩
      intro x a r
      fin_cases r
      · exact hl 2
      · exact hl 0
      · exact hl 1
  obtain ⟨hden,harch,_⟩ := hpoint N hN D₀ E₀ e₀ β₀ rotated law card uniform hlabels integral
  have hM : 1 ≤ M := by
    have hp : (1:ℝ) ≤ bound*N := one_le_mul_of_one_le_of_one_le hbound (by exact_mod_cast hN)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp)
  have hz (φ : K →+* ℂ) (y : A) (i : ι × Fin 3) : ‖φ (z y i)‖ ≤ M := by
    rcases i with ⟨i,r⟩
    fin_cases r
    · exact harch φ y (i,1)
    · exact harch φ y (i,2)
    · exact harch φ y (i,0)
  obtain ⟨_,clear,_,arch,_⟩ := hall (A:=A) j f hf hi L hL hm z N hN
    (fun y i => ⟨(hden y i).2.1,(hden y i).2.2,(hden y i).1⟩) M hM hz
  have hB : 0 < B := Real.exp_pos _
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have allArch (φ : K →+* ℂ) (s : S) (y : A) : ‖φ (values s y)‖ ≤ B*M^deg := by
    have h := arch (InfinitePlace.mk φ) s y
    rw [InfinitePlace.norm_embedding_eq] at h
    change ‖φ (values s y)‖ ≤ Real.exp (Real.log (B*M^deg)) at h
    rwa [Real.exp_log (by positivity)] at h
  refine ⟨clear,allArch,principal_joint_envelope _ _ (by positivity) _ ?_ ?_⟩
  · rintro x ⟨y,s,rfl⟩
    exact clear s y
  · rintro x ⟨y,s,rfl⟩ φ
    exact allArch φ s y
#print axioms threeGridZeroWholeLabelN7
end Q484.ChartPhysical



