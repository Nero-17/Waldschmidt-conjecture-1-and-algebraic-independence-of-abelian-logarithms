import Q484.MixedSlots.ThreeShiftPoleNormalN7
import Q484.MixedSlots.ThreeGridFiniteTransportN7
open Q484.Crystal
open Q484.MixedSlots
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridFiniteGoodN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let n := r^(D+H*k)*(H.factorial*d^H*b)
      let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+R*((D:ℝ)+H)
      0 < n ∧ Real.log n ≤ Real.log b + cost ∧
      ∀ {K A S : Type} [Field K] [NumberField K] (j : F →+* K)
        (f : S → MvPolynomial (ι × Fin 3) K), (∀ s, (f s).totalDegree ≤ D) →
        (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
        ∀ (L : ℝ), 0 ≤ L →
        (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ L) →
        ∀ (z : A → ι × Fin 3 → K) (N : ℕ), 0 < N →
        ∀ (good : A → Prop) {E : FinitePlace K → Type}
          [∀ v, NormedField (E v)] [∀ v, IsUltrametricDist (E v)]
          [∀ v, CharZero (E v)] [∀ v, DecidableEq (E v)]
          (e : ∀ v, K →+* E v), (∀ v x, v x = ‖e v x‖) →
        ∀ (model : ∀ v, ι → WeierstrassCurve.Affine (E v)),
        (∀ v i, ‖(model v i).a₁‖ ≤ 1 ∧ ‖(model v i).a₂‖ ≤ 1 ∧
          ‖(model v i).a₃‖ ≤ 1 ∧ ‖(model v i).a₄‖ ≤ 1 ∧ ‖(model v i).a₆‖ ≤ 1) →
        ∀ (pts : ∀ v i, A → (model v i).Point) (exc : FinitePlace K → Finset A),
        (∀ v y, good y → y ∉ exc v) →
        (∀ v y, y ∉ exc v → ∀ i, pts v i y ≠ 0 ∧
          ‖(N:E v)^2 * affineCoords (model v i) (pts v i y) false‖ ≤ 1 ∧
          ‖(N:E v)^3 * affineCoords (model v i) (pts v i y) true‖ ≤ 1) →
        (∀ v y, good y → ∀ i,
          let x := affineCoords (model v i) (pts v i y) false
          let Y := affineCoords (model v i) (pts v i y) true
          e v (z y (i,0)) = x+(model v i).b₂/12 ∧
          e v (z y (i,1)) = 2*Y+(model v i).a₁*x+(model v i).a₃) →
        (∀ y, good y → ∀ i (v : FinitePlace K), v (((12*N^4:ℕ):K)*z y (i,2)) ≤ 1) →
        ∀ (M : ℝ), 1 ≤ M → (∀ (φ : K →+* ℂ) y, good y → ∀ a, ‖φ (z y a)‖ ≤ M * (N:ℝ)^3) →
        let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
        let values := fun s (y : Subtype good) => eval (z y.val) (Q s)
        let B := Real.exp (L+cost)
        let deg := D+2*H
    let den := Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}
    let r := fun _ : InfinitePlace K => Real.log (B*(M*(N:ℝ)^3)^deg)
    den ≠ ⊥ ∧ (∀ u y, IdealClears den (values u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + Real.log B + (deg:ℝ)*(Real.log 12 + Real.log M + 7*Real.log (N:ℝ)) := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridFiniteTransportN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z N hN good E _ _ _ _ e he model integral pts exc avoid bound coords beta M hM arch
  have normal := threeShiftPoleNormalN7 model integral N pts exc bound
  refine hall (A := Subtype good) j f hf hi L hL hm (fun y => z y.val) N hN ?_ M hM
    (fun φ y => arch φ y.val y.property)
  intro y i a v
  obtain ⟨_,hx,hy⟩ := normal v y.val (avoid v y.val y.property) i
  obtain ⟨ex,ey⟩ := coords v y.val y.property i
  fin_cases a
  · change v (((12*N^4:ℕ):K)*z y.val (i,0)) ≤ 1
    rw [he, map_mul, map_natCast, ex]
    push_cast
    exact hx
  · change v (((12*N^4:ℕ):K)*z y.val (i,1)) ≤ 1
    rw [he, map_mul, map_natCast, ey]
    push_cast
    exact hy
  · exact beta y.val y.property i v

#print axioms threeGridFiniteGoodN7
end Q484.ChartPhysical
