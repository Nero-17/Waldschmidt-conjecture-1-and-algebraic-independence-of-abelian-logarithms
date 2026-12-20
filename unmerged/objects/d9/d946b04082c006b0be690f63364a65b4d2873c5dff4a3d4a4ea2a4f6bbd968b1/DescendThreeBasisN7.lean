import Q484.CrystalFull.DescendThreeFixedN7
import Q484.CrystalFull.DescendThreeSlopeN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.Height Q484.Crystal
open scoped NumberField PeriodPair Classical
set_option maxHeartbeats 2400000 in
theorem descendThreeBasisN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (V : ι → WeierstrassCurve F)
    (input : ∀ i (σ : F →+* ℂ), ∃ L, SignedPointPeriod ((V i).map σ) L)
    (hw : ∀ i, IsIntegral ℤ (V i).a₁ ∧ IsIntegral ℤ (V i).a₂ ∧ IsIntegral ℤ (V i).a₃ ∧
      IsIntegral ℤ (V i).a₄ ∧ IsIntegral ℤ (V i).a₆) (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let n := r^(D+H*k)*(H.factorial*d^H*b)
      let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+R*((D:ℝ)+H)
      0 < n ∧ Real.log n ≤ Real.log b + cost ∧
      ∀ {K A S : Type} [Field K] [NumberField K] [Algebra F K]
        (f : S → MvPolynomial (ι × Fin 3) K), (∀ s, (f s).totalDegree ≤ D) →
        (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
        ∀ (L : ℝ), 0 ≤ L →
        (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ L) →
        ∀ [DecidableEq K] (N : ℕ) [NeZero N],
        let E := fun i => (V i).baseChange K
        ∀ (basis : ∀ i, killedBy N (E i).toAffine.Point ≃+ ZMod N × ZMod N),
        ∃ beta : ∀ i, (E i).toAffine.Point → K,
        (∀ i, JetModelSlopeLaw (E i) (E i) (AddEquiv.refl (killedBy N (E i).toAffine.Point)) (beta i)) ∧
        ∀ (T : A → ∀ i, (E i).toAffine.Point), (∀ y i, N • T y i = 0) →
        let z := fun (y : A) (a : ι × Fin 3) =>
          if T y a.1 = 0 then (0:K) else
          let x := affineCoords (E a.1).toAffine (T y a.1) false
          let v := affineCoords (E a.1).toAffine (T y a.1) true
          ![beta a.1 (T y a.1),x+(E a.1).b₂/12,2*v+(E a.1).a₁*x+(E a.1).a₃] a.2
        let M := 2*(C₀*N)^3
        let Q := fun s => jetManyTransport c (fun t => (P t).map (algebraMap F K)) (fun t => (W t).map (algebraMap F K)) (f s) (algebraMap F K u) H
        let values := fun s y => eval (z y) (Q s)
        let B := Real.exp (L+cost)
        let deg := D+2*H
    let den := Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}
    let r := fun _ : InfinitePlace K => Real.log (B*M^deg)
    den ≠ ⊥ ∧ (∀ u y, IdealClears den (values u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log B + deg * Real.log M := by
  obtain ⟨C₀,hC,d,r,k,R,hd,hr,hR,flow⟩ := descendThreeFixedN7 V input hw c P W u
  refine ⟨C₀,hC,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := flow D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ _ f hf hi L hL hm _ N _ E basis
  have card (i : ι) : Nat.card {P : (E i).toAffine.Point // N • P = 0} = N^2 := by
    change Nat.card (killedBy N (E i).toAffine.Point) = _
    rw [Nat.card_congr (basis i).toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  choose beta law using fun i => descendThreeSlopeN7 (V i) (input i) K N (NeZero.pos N) (card i)
  refine ⟨beta,law,?_⟩
  intro T ht z
  refine hall f hf hi L hL hm z N (NeZero.pos N) E (fun i => AddEquiv.refl _) beta law card ?_
  intro y i
  by_cases h : T y i = 0
  · left
    intro j
    simp only [z,h,if_true]
  · right
    refine ⟨T y i,ht y i,h,?_⟩
    intro x a j
    have eq : jetLabelPoint (AddEquiv.refl (killedBy N (E i).toAffine.Point)) (T y i) = T y i := by
      rw [jetLabelPoint_val _ _ (ht y i)]
      rfl
    dsimp only [z,x,a]
    rw [if_neg h,eq]
#print axioms descendThreeBasisN7
end Q484.ChartPhysical


