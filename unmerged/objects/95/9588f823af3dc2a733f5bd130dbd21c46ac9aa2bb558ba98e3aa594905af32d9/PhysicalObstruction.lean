import Q484.OneEquation.CofinalAnalyticTower
import Q484.OneEquation.QualitativeSourceModel
import Q484.CompareFull.MixedReceiveRun
import Q484.Readout.JetBridge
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
open Q484.QuantTheta
def PhysicalObstruction (expE : (I → ℂ) →+ fieldRows E.total ℂ)
    (R : E.points × Additive (T → Kˣ)) (u₀ v : I ⊕ T → ℂ)
    (k : ℕ) {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
    (b d : ℕ) (ω : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : I ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (K₁ C₁ u T₁ C₂ : ℝ) : Prop :=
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
    ∃ F : ℕ → IntermediateField K L,
    ∃ _nf : ∀ r, NumberField (F r), ∃ _fin : ∀ r, FiniteDimensional K (F r),
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
    ∃ g : ∀ r, (F r ≃ₐ[K] F r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
    ∃ i : K, i ^ 2 = -1 ∧
      ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (K₂ C₀ : ℝ), 0 ≤ C₀ →
      ∀ (b₀ cGrid : ℝ), 43 ≤ b₀ → b₀+5 ≤ z → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ p ∣ N r ∧
      ∃ _nz : NeZero (N r),
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • u₀) ∧
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      (∀ σ₁, g r σ₁ = reindexUnit index (globalLetter label hi ho (Q r) hf σ₁)) ∧
      ∃ ρ : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField (F r) p v₀ v,
        (∀ v, Isometry (ρ v)) ∧ (∀ v a, ρ v (τ a) =
          algebraMap (F r) (receiveField (F r) p v₀ v) (algebraMap K (F r) a)) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^ef ∧
        ∃ σ₀ : F r →ₐ[ℚ] ℂ, (∀ x : F r, σ₀ x = algebraMap L ℂ (x : L)) ∧
          σ₀ (algebraMap K (F r) i) = Complex.I ∧
          ∃ ζ : F r, σ₀ ζ = ZMod.stdAddChar (1 : ZMod (N r)) ∧
            ζ ^ N r = 1 ∧
      ¬ (Q484.Local.complexBallApproximation (F r) ∧
        CommonSource (k := k+1) (d := d₀) (m := m r) (F := F r) K 1 (degree b r (j r):ℝ)
          K₁ C₁ u T₁ C₂ (g r) ((periodDiagonal ω U * jetMatrix v).submatrix index index)ᵀ ∧
        QualitativeReceive K (m r) (degree b r (j r)) (k+1) d₀ p index E₁ K₂ C₀ accuracy
          b₀ cGrid u T₁ C₂ (F r) v₀ (fun w l => ρ w (Γ l)) ω U v σ₀)

theorem physical_obstruction (expE : (I → ℂ) →+ fieldRows E.total ℂ)
    (R : E.points × Additive (T → Kˣ)) (u₀ v : I ⊕ T → ℂ)
    (k : ℕ) {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
    (b d : ℕ) (ω : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : I ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (K₁ C₁ u T₁ C₂ : ℝ) (hω : ω ≠ 0) (hU : IsUnit U.det)
    (tower : CofinalAnalyticTower (L := L) (p := p) E T I expE R u₀ v k index b d ω U σ point₀ mem
      1 K₁ C₁ u T₁ 1 C₂ 1) :
    PhysicalObstruction (L := L) (p := p) E T I expE R u₀ v k index b d ω U σ point₀ mem
      K₁ C₁ u T₁ C₂ := by
  unfold PhysicalObstruction
  unfold CofinalAnalyticTower at tower
  run_tac do dbg_trace "LP_TACTIC 109"
  intro v₀
  run_tac do dbg_trace "LP_TACTIC 110"
  obtain ⟨hm,hover,data⟩ := tower
  run_tac do dbg_trace "LP_TACTIC 111"
  refine ⟨hm,hover,?_⟩
  run_tac do dbg_trace "LP_TACTIC 112"
  intro z E₁ τ Γ
  run_tac do dbg_trace "LP_TACTIC 113"
  obtain ⟨j,q,hj,hD,sel,scale,small,rest⟩ := data
  run_tac do dbg_trace "LP_TACTIC 114"
  refine ⟨j,q,hj,hD,sel,scale,small,?_⟩
  run_tac do dbg_trace "LP_TACTIC 115"
  intro P rows m N expBound ef
  run_tac do dbg_trace "LP_TACTIC 116"
  obtain ⟨W,hw,F,nf,fin,hn,Q,g,i,hi,A,accuracy,hacc,fail⟩ := rest
  run_tac do dbg_trace "LP_TACTIC 117"
  letI : ∀ r, NumberField (F r) := nf
  run_tac do dbg_trace "LP_TACTIC 118"
  letI : ∀ r, FiniteDimensional K (F r) := fin
  run_tac do dbg_trace "LP_TACTIC 119"
  refine ⟨F,nf,fin,hn,Q,g,i,hi,accuracy,hacc,?_⟩
  run_tac do dbg_trace "LP_TACTIC 120"
  intro K₂ C₀ hC₀ b₀ cGrid hb₀ hbz hbc
  let D := fun r => Q484.Scales.degree b r (j r)
  run_tac do dbg_trace "LP_TACTIC 122"
  have mt : Tendsto m atTop atTop := scale.m_top
  run_tac do dbg_trace "LP_TACTIC 123"
  have src := mt.eventually (qualitativeSourceModel (k+1) index hω (isUnit_iff_ne_zero.mp hU) v)
  run_tac do dbg_trace "LP_TACTIC 124"
  have recv := mixedFixedNodes K m D (k+1) d₀ p ef E₁ K₂ C₀ accuracy I T index ω U v
    b₀ cGrid (k+1) u T₁ C₂ hω hU mt
  run_tac do dbg_trace "LP_TACTIC 126"
  refine ((fail K₂ C₀ hC₀ b₀ cGrid hb₀ hbz hbc).and_eventually (src.and (recv.and (mt.eventually (eventually_gt_atTop 1))))).mono ?_
  rintro r ⟨⟨hp',nz,hQ,hdiv,more⟩,model,fixed,hm₁⟩
  run_tac do dbg_trace "LP_TACTIC 128"
  letI : NeZero (N r) := nz
  run_tac do dbg_trace "LP_TACTIC 129"
  letI := vectorAction E T (F r)
  run_tac do dbg_trace "LP_TACTIC 130"
  obtain ⟨label,hlab,hinj,honto,hfixed,hg,ρ,isom,hρ,bound,σ₀,hσ₀,hI,ζ,hζ,hroot,test⟩ := more
  run_tac do dbg_trace "LP_TACTIC 131"
  refine ⟨hp',nz,hQ,hdiv,label,hlab,hinj,honto,hfixed,hg,ρ,isom,hρ,
    bound,σ₀,hσ₀,hI,ζ,hζ,hroot,?_⟩
  rintro ⟨fw,source,receive⟩
  run_tac do dbg_trace "LP_TACTIC 134"
  rcases test with bad | ⟨_,_,S,hindex,hsampled,grid⟩
  · apply bad
    intro nz'
    exact model i hi (Nat.cast_nonneg _) bound fw source
  · have origin : pureCoordinates (k+1) ((algebraMap ℚ K) ∘ jetDirection (I ⊕ T) ℚ ∘ index) =
        fun w => ∏ a, jetDirection (I ⊕ T) K (index (w a)) := by
      funext w
      apply Finset.prod_congr rfl
      intro a _
      simpa using
        congrFun (jetDirection_cast (I ⊕ T) K) (index (w a))
    rw [origin] at grid
    have hm' : 1 < (m r:ℝ) := by exact_mod_cast hm₁
    have hx : 0 < Q484.Scales.X (m r) :=
      div_pos (Real.log_pos hm') (Real.log_pos (by norm_num))
    letI : Nonempty (Fin ⌈Q484.Scales.X (m r)^3⌉₊) := ⟨⟨0,Nat.ceil_pos.mpr (by positivity)⟩⟩
    have run : MixedFixedNodes K m D (k+1) d₀ p ef E₁ K₂ C₀ accuracy I T index ω U v
        b₀ cGrid (k+1) u T₁ C₂ r (liftedJet K index) ((periodDiagonal ω U).submatrix index index)
        S τ Γ v₀ := fixed A _ _ S τ Γ v₀ grid
    letI := Fintype.ofFinite S
    exact qualitativeReceiveFalse K m D (k+1) d₀ p ef index E₁ K₂ C₀ accuracy b₀ cGrid
      (k+1) u T₁ C₂ r (F r) v₀ τ Γ ρ hρ ω U v σ₀ ζ hζ hroot bound fw S hindex hsampled run receive

#print axioms physical_obstruction
end Q484.OneEquation
