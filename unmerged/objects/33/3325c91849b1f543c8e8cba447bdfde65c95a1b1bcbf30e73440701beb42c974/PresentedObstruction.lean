import Q484.OneEquation.ChartObstruction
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

open NormedSpace Topology Q484.AddChange
attribute [local instance] VectorExtension.ambientTopology
theorem presented_obstruction {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T] [DecidableEq T]
    {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left] (E : VectorExtension A)
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (R : E.points) {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d))
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (u : Kˣ) (a : T → Kˣ) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    [Nonempty (Fin d ⊕ T)]
    (ex : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin d) ℤ ex.ker)
    (co : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) ≃ₗ[ℂ] (Fin d → ℂ))
    (good : E.goodParameters C) [IsScalarTower ℚ K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (hexp : complexExponential E ex) (onto : Function.Surjective ex)
    (ht : ∀ a, co a = chartDerivative (baseChart ℂ C) a)
    (fw : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    (witness : PresentedWitness (Ω := Ω) (p := p) E R C l hn expA u a logp hl ex basis co good) :
    letI : IsUltrametricDist L := (local_norm p L).1
    ∃ (m : ℕ) (f : A.variety.left ⟶ space (Veronese.Coord (Fin m)) K),
      IsClosedImmersion f ∧ f ≫ projection (Veronese.Coord (Fin m)) K = A.variety.hom ∧
      Nonempty (f ⁻¹ᵁ U K none) ∧
    ∃ (Z : E.total.left.Opens) (ρ : Type) (_ : Fintype ρ) (X : ρ → Γ(E.total.left,Z)),
      E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) = Z ∧
      IsAffineOpen Z ∧ Function.Surjective (MvPolynomial.aeval (R := K) X) ∧
    Q484.ChartPhysical.SourcePresentation E Z X ∧
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin d → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → expA (x + y) = expA x + expA y) ∧
    ∃ Cbad : ℕ, ∀ W ∈ 𝓝 (0 : Fin d → L), ∀ V ∈ 𝓝 (0 : L),
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          exp (((j : L) / (N : L)) * (logp (M.2.toMul i)).toAdd)) ∧
      ∃ r : MvPolynomial (Fin d ⊕ T) ℚ, r ≠ 0 ∧
        MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r = 0 ∧
      (∀ z : T → ℤ, (∏ i, (M.2.toMul i : K) ^ z i) = 1 → z = 0) ∧
      ∃ (j : ℤ) (hx : pointSupport E.total (j • M.1).toMul ∈ Z),
      jetControl E C good expA (receivingRegular E Z X hx) H δ ∧
      (∀ i, ‖Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd) i‖ ≤ δ/2) ∧
      (∀ i, ‖(logp (M.2.toMul i)).toAdd‖ ≤ (p:ℝ)⁻¹/2) ∧
      (∀ (N : ℕ) [NeZero N], ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) none →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E Z X H (Y + expA (t • l M.1))) ∧
      MarkedReceivers (Ω := Ω) E p M expA (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
        good (receivingRegular E Z X hx) H δ Cbad (mixed_closure_base E C l hn logp hl M) ∧
    ∃ (frame : ((Fin d) → ℂ) ≃ₗ[ℂ] (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) (y : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) (w : T → ℂ),
    (∀ i, frame (Pi.single i 1) = (basis i : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))) ∧
    (∀ z, ex (frame z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) ∧
    complexProductExp (ex.comp frame.toLinearMap.toAddMonoidHom)
      (Sum.elim (frame.symm y) (complexTorusFrame.symm w)) =
      vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T M) ∧
    let k := Fintype.card (Fin d ⊕ T) * max 2 r.totalDegree - 1
    let σ := IsScalarTower.toAlgHom ℚ K L
    let point₀ := Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
    let mem := mixed_closure_base E C l hn logp hl M
    let U := ω • period (T := T) (periodMatrix frame co)⁻¹ ω⁻¹
    U *ᵥ (Sum.elim (co y) w) = ω • Sum.elim (frame.symm y) (complexTorusFrame.symm w) ∧
    2 ≤ k+1 ∧
    ∀ {dim ell : ℕ} (bix : Fin dim ≃ Fin d ⊕ T) (ιe : Fin ell ≃ Letter (Fin d ⊕ T))
    (target : ℝ), 49 ≤ target →
    let C₁ := receivingRegular E Z X hx
    letI := (sectionConstants C₁).toAlgebra
    ∃ (D : Fin d → Derivation K Γ(E.total.left,C₁.U) Γ(E.total.left,C₁.U))
      (P : Fin d → ρ → MvPolynomial ρ K),
      (∀ i j, aeval C₁.coord (P i j) = D i (C₁.coord j)) ∧
      SectionDirectionsL (E := E) C₁ C good (fun i => D i) ∧
      (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C₁.U,
          ∀ s i, Lie.eval _ _ (co.symm (Pi.single i 1)) ((translatedSectionChart C₁ y hy s).germ ()) =
            sectionValue C₁.U (D i s) y.toMul.left hy) ∧
      ∃ d₁ : ℕ, (∀ α : {x : ℝ // 0 ≤ x}, ∃ b : ℕ, ∀ m aux, PaperScale m aux →
      ∀ᶠ j in atTop, uniformRowsAt (L := Ω) E C₁ frame ex co bix ιe y w (fun i => D i)
        target k (k+1) d₁ α b (m j) (aux j)) ∧
    ∀ (c w₀ : ℕ), 1 ≤ w₀ → ∀ cost C₂ : ℝ,
      ((towerLargeExponent d₁ w₀+130:ℕ):ℝ) ≤ cost → 2 ≤ C₂ →
    ∃ m aux, PaperScale m aux ∧ ∃ accuracy : ℝ, 0 < accuracy ∧
      ∀ K₂ C₀ b₀ cGrid : ℝ, 0 ≤ C₀ → 43 ≤ b₀ →
        b₀+5 ≤ max (10 * ((2*(k+1+65):ℕ):ℝ)) (cost+3) → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ ReceiveLayer (L := Ω) (p := p) E C₁ frame ex co bix ιe y w D M k d₁ c w₀
        σ point₀ mem cost target C₂ K₂ C₀ b₀ cGrid accuracy (m r) (aux r) := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨m,f,closed,proj,nonemp,Z,ρ,inst,X,eqZ,haff,gen,present,H,δ,hH,hδ,hδ1,add,Cbad,localData⟩ := witness
  refine ⟨m,f,closed,proj,nonemp,Z,ρ,inst,X,eqZ,haff,gen,present,H,δ,hH,hδ,hδ1,add,Cbad,?_⟩
  intro W hW V hV
  obtain ⟨e,k,he,hk,v,M,hM,dense,unit,indep,tor,hw,hv,div,r,hr,root,free,j,hx,jet,small,htor,
    bound,recv,analytic⟩ := localData W hW V hV
  refine ⟨e,k,he,hk,v,M,hM,dense,unit,indep,tor,hw,hv,div,r,hr,root,free,j,hx,jet,small,htor,
    bound,recv,?_⟩
  exact chart_obstruction (L := Ω) (p := p) E M ex basis co C l hn logp hl r ball
    (fun i => (small i).trans (by linarith)) analytic hexp onto Z X present fw hx good ht haff gen

#print axioms presented_obstruction
end Q484.OneEquation
