import Q484.OneEquation.MissingReceiveLayer
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

open Q484.Signed Q484.Criterion Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression

theorem chart_obstruction {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [CharZero L] [IsAlgClosed L] [IsGalois K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left]
    (E : VectorExtension A) {n : ℕ} {T : Type} [Fintype T] [DecidableEq T] [Nonempty (Fin n ⊕ T)]
    (R : E.points × Additive (T → Kˣ))
    (ex : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin n) ℤ ex.ker) (t : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) ≃ₗ[ℂ] ((Fin n) → ℂ))
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    [Algebra K Cp] [IsScalarTower ℚ ℚ_[p] Cp]
    (chart : E.parameters (Fin n)) (logA : E.points →+ ((Fin n) → Cp)) (hl : E.normalizedLog p chart logA)
    (logp : Kˣ →* Multiplicative Cp) (hg : NormalizedLog p (algebraMap K Cp) logp)
    (f : MvPolynomial ((Fin n) ⊕ T) ℚ)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (small : ∀ i, ‖Sum.elim (logA R.1) (fun j => (logp (R.2.toMul j)).toAdd) i‖ ≤ 1)
    (witness : AnalyticWitness (L := L) (p := p) E T (Fin n) R ex basis t chart logA hl logp hg f)
    (hexp : complexExponential E ex) (onto : Function.Surjective ex)
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X)
    (fw : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    {base : fieldSource K ⟶ E.total} (hx : pointSupport E.total base ∈ Z)
    (good : E.goodParameters chart)
    (ht : ∀ a, t a = chartDerivative (baseChart ℂ chart) a)
    (haff : IsAffineOpen Z) (gen : Function.Surjective (MvPolynomial.aeval (R := K) X)) :
    ∃ (frame : ((Fin n) → ℂ) ≃ₗ[ℂ] (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) (y : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) (w : T → ℂ),
    (∀ i, frame (Pi.single i 1) = (basis i : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))) ∧
    (∀ z, ex (frame z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) ∧
    complexProductExp (ex.comp frame.toLinearMap.toAddMonoidHom)
      (Sum.elim (frame.symm y) (complexTorusFrame.symm w)) =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R) ∧
    let k := Fintype.card (Fin n ⊕ T) * max 2 f.totalDegree - 1
    let σ := IsScalarTower.toAlgHom ℚ K Cp
    let point₀ := Sum.elim (logA R.1) (fun i => (logp (R.2.toMul i)).toAdd)
    let mem := mixed_closure_base E chart logA hl logp hg R
    let U := ω • period (T := T) (periodMatrix frame t)⁻¹ ω⁻¹
    U *ᵥ (Sum.elim (t y) w) = ω • Sum.elim (frame.symm y) (complexTorusFrame.symm w) ∧
    2 ≤ k+1 ∧
    ∀ {dim l : ℕ} (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (target : ℝ), 49 ≤ target →
    let C := receivingRegular E Z X hx
    letI := (sectionConstants C).toAlgebra
    ∃ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
      (∀ i j, aeval C.coord (P i j) = D i (C.coord j)) ∧
      SectionDirectionsL (E := E) C chart good (fun i => D i) ∧
      (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
            sectionValue C.U (D i s) y.toMul.left hy) ∧
      ∃ d : ℕ, (∀ α : {x : ℝ // 0 ≤ x}, ∃ b : ℕ, ∀ m aux, PaperScale m aux →
      ∀ᶠ j in atTop, uniformRowsAt (L := L) E C frame ex t bix ιe y w (fun i => D i)
        target k (k+1) d α b (m j) (aux j)) ∧
    ∀ (c w₀ : ℕ), 1 ≤ w₀ → ∀ cost C₂ : ℝ,
      ((towerLargeExponent d w₀+130:ℕ):ℝ) ≤ cost → 2 ≤ C₂ →
    ∃ m aux, PaperScale m aux ∧ ∃ accuracy : ℝ, 0 < accuracy ∧
      ∀ K₂ C₀ b₀ cGrid : ℝ, 0 ≤ C₀ → 43 ≤ b₀ →
        b₀+5 ≤ max (10 * ((2*(k+1+65):ℕ):ℝ)) (cost+3) → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ ReceiveLayer (L := L) (p := p) E C frame ex t bix ιe y w D R k d c w₀
        σ point₀ mem cost target C₂ K₂ C₀ b₀ cGrid accuracy (m r) (aux r) := by
  obtain ⟨frame,y,w,hframe,ker,marked,all⟩ :=
    missing_layer E T (Fin n) R ex basis t chart logA hl logp hg f ball small witness
  refine ⟨frame,y,w,hframe,ker,marked,?_⟩
  intro k σ point₀ mem U
  have init := all (Fintype.equivFin (Letter (Fin n ⊕ T))).symm 0 0 le_rfl 45 49 2
    le_rfl le_rfl
  refine ⟨init.1,init.2.1,?_⟩
  intro dim l bix ιe target hT C
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,P,hP,hD,harch,d,rows⟩ := jointChartRows (L := L) E frame ex hexp onto ker t Z X
    present fw bix ιe y hx init.2.1 w target k chart good ht haff gen
  refine ⟨D,P,hP,hD,harch,d,rows,?_⟩
  apply missing_receive_layer (L := L) (p := p) E C frame ex t bix ιe y w D P hP R target
    k d σ point₀ mem rows
  intro K₁ C₁ hC₁ cost C₂ hc
  exact (all ιe K₁ C₁ hC₁ cost target C₂ hT hc).2.2

#print axioms chart_obstruction
end Q484.OneEquation
