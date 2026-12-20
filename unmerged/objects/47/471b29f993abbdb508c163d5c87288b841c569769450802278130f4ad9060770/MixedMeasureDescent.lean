import Q484.QuantFull.MixedIndependence
import Q484.QuantFull.MeasureScaling
import Q484.MixedFull.AnalyticFailure
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.QuantTheta
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace Q484.Mixed Q484.Quant
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem mixedMeasureDescent (refs : MixedArithmeticReferences) (main : allPlacesMixedLogarithm)
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra Ω L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {B : AbelianVariety Ω} {U : VectorExtension B} (hu : U.universal)
    {n : ℕ} {C : U.parameters (Fin n)} (hc : U.goodParameters C)
    {log : U.points →+ (Fin n → L)} (hl : U.normalizedLog p C log)
    {x : U.points} (hd : B.cyclicDense (U.project (fieldSource Ω) x))
    {T : Type} [Fintype T] {w : Ωˣ} (hw : (w : Ω) = p)
    {b : T → Ωˣ} (hb : independentModP w b)
    {f : Ωˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap Ω L) f)
    {r : ℕ} {D : ℝ}
    (failure : ¬ IntegralMeasure (Sum.elim (log x) (fun i => (f (b i)).toAdd)) r D) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (c : E.parameters (Fin n)) (l : E.points →+ (Fin n → L)) (R : E.points)
      (u : Kˣ) (a : T → Kˣ) (g : Kˣ →* Multiplicative L),
      (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ E.goodParameters c ∧
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      ∃ hl : E.normalizedLog p c l,
      DenseRange (fun m : ℤ => pointSupport A.variety (m • E.project (fieldSource K) R).toMul) ∧
      (u : K) = p ∧ independentModP u a ∧ ∃ hg : NormalizedLog p (algebraMap K L) g,
      (∀ [Algebra K ℂ], bostPeriods E) ∧
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    ∃ (exp : V →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin n) ℤ exp.ker)
      (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)),
      Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      (∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)) ∧
      (∀ x, t x = chartDerivative (baseChart ℂ c) x) ∧
      (∀ i j, Lie.eval _ _ (t.symm (Pi.single i 1)) ((baseChart ℂ c).germ j) =
        if j = i then 1 else 0) ∧
      ∃ expA : (Fin n → L) → E.ambientPoints L, ContinuousAt expA 0 ∧ expA 0 = 0 ∧
        (∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), expA (z.1 + z.2) = expA z.1 + expA z.2) ∧
        HasFDerivAt (E.ambientCoord c ∘ expA) (ContinuousLinearMap.id L (Fin n → L)) 0 ∧
        (∀ {b : ℕ} (D : E.parameters (Fin b)), AnalyticAt L (E.ambientCoord D ∘ expA) 0) ∧
        let x₀ := Sum.elim (l R) (fun i => (g (a i)).toAdd)
        x₀ = Sum.elim (log x) (fun i => (f (b i)).toAdd) ∧
        AlgebraicIndependent ℚ x₀ ∧ ¬ IntegralMeasure x₀ r D := by
  classical
  have ind := mixedIndependence main dense hu hc hl hd hw hb hf
  obtain ⟨K,fK,nK,aK,ac,bK,tower,A,E,c,l,R,a,ha,hi,hU,hU',hC,hC',hlog,hdy,hy⟩ :=
    mixed_number_field_log b hu C hc log hl x hd
  let u : Kˣ := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have he : algebraMap K Ω (u : K) = (w : Ω) := by
    change algebraMap K Ω (p : K) = _
    rw [map_natCast,hw]
  have hi' := independent_descent hb u he a ha
  let g := f.comp (Units.map (algebraMap K Ω).toMonoidHom)
  have hg : NormalizedLog p (algebraMap K L) g := hf.restrict (F := K)
  have ht : (fun i => (g (a i)).toAdd) = (fun i => (f (b i)).toAdd) := by
    funext i
    have ha' : Units.map (algebraMap K Ω).toMonoidHom (a i) = b i := Units.ext (ha i)
    change (f (Units.map (algebraMap K Ω).toMonoidHom (a i))).toAdd = _
    rw [ha']
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨τ,hτ⟩ := complexLift Ω σ
  letI := σ.toRingHom.toAlgebra
  letI := τ.toRingHom.toAlgebra
  letI : IsScalarTower K Ω ℂ := lift_tower σ τ hτ
  obtain ⟨ex,basis,comparison,co,onto,hexp,inc,hco,hev⟩ :=
    chart_periods E c hC (refs.periods K Ω A E hU')
  obtain ⟨e,he₀,h0,add,hder,han⟩ := E.local_exp_all p L c hC
  refine ⟨K,fK,nK,aK,ac,bK,tower,inferInstance,inferInstance,inferInstance,
    A,E,c,l,R,u,a,g,hi,hU,hU',hC,hC',hlog,hdy,rfl,hi',hg,?_,
    ex,basis,comparison,co,onto,hexp,inc,hco,hev,e,he₀,h0,add,hder,han,?_⟩
  · intro _
    exact refs.periods K Ω A E hU'
  · dsimp only
    rw [hy,ht]
    exact ⟨rfl,ind,failure⟩

theorem mixedMarkedFailure {F I T L : Type} [Field F] [NontriviallyNormedField L]
    [IsUltrametricDist L] {A : AbelianVariety F} {E : VectorExtension A}
    (l : E.points →+ (I → L)) (g : Fˣ →* Multiplicative L)
    {R : E.points} {a : T → Fˣ} {r : ℕ} {D : ℝ} (hD : 0 < D)
    (failure : ¬ IntegralMeasure (Sum.elim (l R) (fun i => (g (a i)).toAdd)) r D)
    {k : ℕ} (hk : 0 < k) {M : E.points × Additive (T → Fˣ)}
    (hM : M.1 = k • R) (hg : ∀ i, g (M.2.toMul i) = (g (a i)) ^ k) :
    ¬ IntegralMeasure (Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)) r D := by
  intro good
  refine failure (IntegralMeasure.of_nat_mul hk hD ?_)
  have heq : (fun i => (k : L) * Sum.elim (l R) (fun i => (g (a i)).toAdd) i) =
      Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd) := by
    funext i
    rcases i with i | i
    · simp [hM, nsmul_eq_mul]
    · rw [Sum.elim_inr, Sum.elim_inr, hg i]
      exact (nsmul_eq_mul k (g (a i)).toAdd).symm
  rwa [heq]

end Q484.QuantTheta

