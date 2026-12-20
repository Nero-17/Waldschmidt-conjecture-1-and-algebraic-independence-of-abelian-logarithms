import Q484.OneEquation.NodeExclusion
import Q484.OneEquation.JetGeometry
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
open Q484.Mixed Q484.Division Q484.Geometry NumberField
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]


set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
open scoped NumberField
open Q484.Signed IsDedekindDomain
theorem jet_exclusion (milne : A.MilneFiniteFlat)
    (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b₁ : T → Kˣ) (hb : ∀ i, b₁ i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k₀ : ℕ) (hk₀ : 0 < k₀) (units : R.2.toMul = fun i => (a i / b₁ i) ^ k₀)
    (model : milneGoodModel A) (etale : milneNormalization L A)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u₀ : I ⊕ T → ℂ)
    (hu₀ : complexProductExp expE u₀ =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R))
    (cd : ∃ c₂ : ℕ, 0 < c₂ ∧ SchemeRemond E T R c₂ L)

    (k : ℕ) {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
    (ω : ℂ) (hω : ω ≠ 0) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (hU : IsUnit U.det)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (f : MvPolynomial (I ⊕ T) ℚ) (hf : f ≠ 0) (r₀ : ℕ) (hpow : f.totalDegree ≤ r₀)
    (length : k+1 = Fintype.card (I ⊕ T) * r₀)
    (σ : K →ₐ[ℚ] Cp) (point₀ : I ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (zero : aeval point₀ f = 0)
    (imag : K) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u)
    (den₀ : ℕ) (hd₀ : 0 < den₀) :
    let h := periodVector ω U u₀ ∘ index
    let e := index.symm (.inl ())
    let b := 100 * d₀^(k+1) * (k+1)
    let d := Fintype.card (Fin (k+1) → Fin d₀)
    let K₀ := liftedJet K index
    let e₀ := (algebraMap ℚ K) ∘ jetDirection (I ⊕ T) ℚ ∘ index
    let D := (periodDiagonal ω U).submatrix index index
    let v₀ := markedPlace σ.toRingHom
    ∃ _max : v₀.IsMaximal, ∃ _over : v₀.LiesOver (Ideal.span {(p : ℤ)}),
    let z := max (10 * ((2*(k+1+65):ℕ):ℝ)) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    let τ := groundMap p σ
    let Γ := fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (primeWindowSet (window b r (j r)))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (primeWindowSet (window b r (j r))) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧

    let P := fun r => primeWindowSet (window b r (j r))
    let rows := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i))
      (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)
    let m := fun r => sampledIndex (rows r) (P r) (q r)
    let N := fun r => (m r)^(k+1)
    let expBound := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    let ef := (k+1)*(expBound+1)+1
    ∃ W : Finset ℕ, (∀ q ∈ W, Nat.Prime q) ∧ ∃ F : ℕ → IntermediateField K L,
    ∃ _nf : ∀ r, NumberField (F r), (∀ r, FiniteDimensional K (F r)) ∧
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
    ∃ g : ∀ r, (F r ≃ₐ[K] F r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
    (∀ᶠ r in atTop, Module.finrank K (F r) ≤ N r ^ expBound ∧
    unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
    (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * (N r : ℝ) ^ (expBound + 1) ∧
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • u₀) ∧
    (∀ t : Lˣ, t ^ N r = 1 → ∃ a₀ : (F r)ˣ,
      Units.map (algebraMap (F r) L).toMonoidHom a₀ = t) ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      ∀ σ₁, g r σ₁ = reindexUnit index (globalLetter label hi ho (Q r) hf σ₁)) ∧
      (∀ r, ∃ ρ : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField (F r) p v₀ v,
        (∀ v, Isometry (ρ v)) ∧ ∀ v a, ρ v (τ a) =
          algebraMap (F r) (receiveField (F r) p v₀ v) (algebraMap K (F r) a)) ∧
      (∀ᶠ r in atTop, ¬ p ∣ N r) ∧
      (∃ i : K, i ^ 2 = -1 ∧ ∀ᶠ r in atTop,
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^ef ∧
        ∃ σ₀ : F r →ₐ[ℚ] ℂ, (∀ x : F r, σ₀ x = algebraMap L ℂ (x : L)) ∧
          σ₀ (algebraMap K (F r) i) = Complex.I ∧
          ∀ [NeZero (N r)], ∃ ζ : F r, σ₀ ζ = ZMod.stdAddChar (1 : ZMod (N r)) ∧
            ζ ^ N r = 1) ∧
      ((∀ᶠ r in atTop, ∀ [NeZero (N r)],
        ModelAt K (F r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
          ef power den₀ E₁ K₁ C₁ u T₁ A₁ C₂ ⊥ (g r) h) →
    ∃ A : (Fin (k+1) → Fin d₀) → MvPolynomial (I ⊕ T) K,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates (k+1) (τ ∘ e₀) ∧
      ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (K₁ C₀ : ℝ), 0 ≤ C₀ →
      ∀ (b₀ cGrid : ℝ), 43 ≤ b₀ → b₀+5 ≤ z → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, h (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
          NodeGrid K m (fun r => Q484.Scales.degree b r (j r)) (k+1) d₀ p ef
            E₁ K₁ C₀ accuracy (I ⊕ T) (pureCoordinates (k+1) e₀) A b₀ cGrid
            (k+1) u T₁ A₁ C₂ r K₀ D S τ Γ v₀) := by
  intro h e b d K₀ e₀ D
  have he : h e ≠ 0 := by
    simpa only [h,e,Function.comp_apply,Equiv.apply_symm_apply] using
      (show periodVector ω U u₀ (.inl ()) ≠ 0 from hω)
  obtain ⟨C,_,growth⟩ := periodVector_orbit_growth ω hω U u₀
  have orbit : ∀ z, ∃ u : I ⊕ T → ℂ, direction K₀ e₀ (algebraMap K ℂ) D z =
      ((shearFin index).map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ (C:ℝ)*(1+‖z‖)^C := by
    intro z
    obtain ⟨u,hu,hbound⟩ := growth z
    refine ⟨u,?_,hbound⟩
    unfold K₀ e₀ D h
    rw [liftedJet_direction, shearFin_mulVec, hu]
  obtain ⟨c,hc⟩ := sample_readout_fin index f r₀ hpow ω U length
  let g := MvPolynomial.map (algebraMap ℚ K) f
  have hg : g ≠ 0 := by
    intro eq
    exact hf (MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
      (eq.trans (map_zero _).symm))
  have read : ∀ z, continuousRationalFunctional ℂ c
      (polynomialSample (k+1) K₀ e₀ (algebraMap K ℂ) D z) =
      U.det ^ r₀ * eval₂Hom (algebraMap K ℂ) z g := by
    intro z
    change continuousRationalFunctional ℂ c (pureCoordinates (k+1)
      (direction K₀ e₀ (algebraMap K ℂ) D z)) = _
    unfold K₀ e₀ D g
    rw [liftedJet_direction, eval₂_lift_rat]
    exact hc z
  have hi : LinearIndependent ℂ ![direction K₀ e₀ (algebraMap K ℂ) D 0,
      direction K₀ e₀ (algebraMap K ℂ) D 1] := by
    unfold K₀ e₀ D
    rw [liftedJet_direction, liftedJet_direction]
    exact period_pair_fin index hω hU zero_ne_one
  have hz : eval₂Hom σ.toRingHom point₀ g = 0 := by
    have hh : ∀ q : MvPolynomial (I ⊕ T) ℚ,
        eval₂Hom σ.toRingHom point₀ (MvPolynomial.map (algebraMap ℚ K) q) = aeval point₀ q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp only [map_add,hf,hg]
      | mul_X f i hf => simp only [map_mul,MvPolynomial.map_X,eval₂Hom_X',aeval_X,hf]
    exact (hh f).trans zero
  exact node_exclusion E T I (p := p) (b := b) (d := d) milne R dense tors powers a b₁ hb hind
    k₀ hk₀ units model etale expE onto ker u₀ hu₀ cd k index h e rfl he rfl K₀ e₀ D C C
    orbit g hg c _ (pow_ne_zero r₀ hU.ne_zero) read 0 1 hi σ point₀ mem
    (liftedJet_det K index) (period_block_det index hω hU) hz imag himag hk flux seed power
    K₁ C₁ hC₁ u T₁ A₁ C₂ hT₁ hu den₀ hd₀

#print axioms jet_exclusion
end Q484.OneEquation
