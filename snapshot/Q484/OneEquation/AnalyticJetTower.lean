import Q484.OneEquation.ActualMixedWitness
import Q484.MixedFull.MixedAnalyticNodes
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
open Matrix
def AnalyticJetTower (expE : (I → ℂ) →+ fieldRows E.total ℂ)
    (R : E.points × Additive (T → Kˣ)) (u₀ v : I ⊕ T → ℂ)
    (k : ℕ) {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
    (b d : ℕ) (ω : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : I ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (power : ℕ) (K₁ C₁ u T₁ A₁ C₂ : ℝ) (den₀ : ℕ) : Prop :=
    let v₀ := markedPlace σ.toRingHom
    ∃ _max : v₀.IsMaximal, ∃ _over : v₀.LiesOver (Ideal.span {(p : ℤ)}),
    let z := max (10 * ((2*(k+1+65):ℕ):ℝ)) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    let τ := groundMap p σ
    let Γ := fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => index.symm (.inl ())) (fun x => ∏ j, (periodVector ω U v ∘ index) (x j)) (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (primeWindowSet (window b r (j r)))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, (periodVector ω U v ∘ index) (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (primeWindowSet (window b r (j r))) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧

    let P := fun r => primeWindowSet (window b r (j r))
    let rows := fun r => Q484.General.stageSystem (fun x => ∏ i, (periodVector ω U v ∘ index) (x i))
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
      ((∃ᶠ r in atTop, ¬ ∀ [NeZero (N r)],
        ModelAt K (F r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
          ef power den₀ E₁ K₁ C₁ u T₁ A₁ C₂ ⊥ (g r) (periodVector ω U v ∘ index)) ∨
    ∃ A : (Fin (k+1) → Fin d₀) → MvPolynomial (I ⊕ T) K,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates (k+1) (τ ∘ ((algebraMap ℚ K) ∘ jetDirection (I ⊕ T) ℚ ∘ index)) ∧
      ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (K₁ C₀ : ℝ), 0 ≤ C₀ →
      ∀ (b₀ cGrid : ℝ), 43 ≤ b₀ → b₀+5 ≤ z → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, (periodVector ω U v ∘ index) (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
          MixedAnalyticNodes K m (fun r => Q484.Scales.degree b r (j r)) (k+1) d₀ p ef
            E₁ K₁ C₀ accuracy I T (pureCoordinates (k+1) ((algebraMap ℚ K) ∘ jetDirection (I ⊕ T) ℚ ∘ index)) A b₀ cGrid
            (k+1) u T₁ A₁ C₂ r (liftedJet K index) ((periodDiagonal ω U).submatrix index index) S τ Γ v₀)

theorem analytic_jet_tower (expE : (I → ℂ) →+ fieldRows E.total ℂ)
    (R : E.points × Additive (T → Kˣ)) (u₀ v : I ⊕ T → ℂ)
    (k : ℕ) {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
    (b d : ℕ) (ω : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : I ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (power : ℕ) (K₁ C₁ u T₁ A₁ C₂ : ℝ) (den₀ : ℕ)
    (tower : MixedJetTower (L := L) (p := p) E T I expE R u₀ v k index b d ω U σ point₀ mem
      power K₁ C₁ u T₁ A₁ C₂ den₀) :
    AnalyticJetTower (L := L) (p := p) E T I expE R u₀ v k index b d ω U σ point₀ mem
      power K₁ C₁ u T₁ A₁ C₂ den₀ := by
  unfold AnalyticJetTower
  unfold MixedJetTower at tower
  intro v₀
  obtain ⟨hm,hover,data⟩ := tower
  refine ⟨hm,hover,?_⟩
  intro z E₁ τ Γ
  obtain ⟨j,q,hj,hD,sel,scale,small,rest⟩ := data
  refine ⟨j,q,hj,hD,sel,scale,small,?_⟩
  intro P rows m N expBound ef
  obtain ⟨W,hw,F,nf,hF,hn,Q,g,fields,places,prime,roots,test⟩ := rest
  refine ⟨W,hw,F,nf,hF,hn,Q,g,fields,places,prime,roots,?_⟩
  by_cases models : ∀ᶠ r in atTop, ∀ [NeZero (N r)],
    ModelAt K (F r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
      ef power den₀ E₁ K₁ C₁ u T₁ A₁ C₂ ⊥ (g r) (periodVector ω U v ∘ index)
  · right
    obtain ⟨A,hA,accuracy,hacc,run⟩ := test models
    refine ⟨A,hA,accuracy,hacc,?_⟩
    intro K₂ C₀ hC₀ b₀ cGrid hb₀ hbz hbc
    apply (run K₂ C₀ hC₀ b₀ cGrid hb₀ hbz hbc).mono
    rintro r ⟨hp',S,idx,bound,grid⟩
    refine ⟨hp',S,idx,bound,?_⟩
    exact mixedAnalyticNodes K m (fun r => degree b r (j r)) (k+1) d₀ p ef
      E₁ K₂ C₀ accuracy I T _ A b₀ cGrid (k+1) u T₁ A₁ C₂ r _ _ S τ Γ v₀ grid
  · left
    exact not_eventually.mp models

#print axioms analytic_jet_tower
end Q484.OneEquation
