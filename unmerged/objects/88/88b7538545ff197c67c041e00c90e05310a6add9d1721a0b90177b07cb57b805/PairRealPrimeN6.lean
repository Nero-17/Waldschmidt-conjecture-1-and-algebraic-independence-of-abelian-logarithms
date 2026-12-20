import Q484.JointCrystal.Entry74Classical19
import Q484.Crystal.PairJointPrimeN6
open Q484.Readout
open Filter Q484.Division
open Q484.CrystalFull Q484.Crystal Q484.Height
attribute [local instance] weierstrassAction
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open Q484.Geometry WeierstrassCurve.Affine Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart AlgebraicGeometry Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

def PairClassicalN6 {S : Type} [Fintype S] [DecidableEq S]
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω] [Algebra L ℂ] [IsScalarTower L Ω ℂ]
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ) (W₀ : Option S → WeierstrassCurve.Affine L) (z₀ : ∀ i, CurveBetti (W₀ i) Ω) : Prop :=
    ∀ motive : (W : Option S → WeierstrassCurve.Affine L) → (∀ i, CurveBetti (W i) Ω) → Prop,
  (∀
    (M : Option S → ManyNodeVectorModel L) (g₂ g₃ : Option S → L)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : L →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (betti : ∀ i, CurveBetti (markedShort (g₂ i) (g₃ i)) Ω)
    (hper : ∀ i, (betti i).Λ = (R i).Λ)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (hzeta : ∀ i, (E i).ζ = (R i.1).ζ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 0 r =
      (betti i.1).Λ (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 1 r =
      (R i.1).quasi (if r = 0 then (1,0) else (0,1)))
    (hX : ∀ i, (E i).X = FW.wp (R i.1).periods)
    (hbase : ∀ i : Option S × Fin 2, algebraMap Ω ℂ (algebraMap L Ω (g₂ i.1)) = (E i).g₂)

    (hS : ∀ i, (E i).S = (R i.1).S)
    (hXC : ∀ i, (E i).X = (R i.1).X)
    (hY : ∀ i, (E i).Y = (R i.1).Y)
    (uD : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange Ω).baseChange ℂ))
    (b : ∀ i, (M i).A.pointsOver Ω ≃+ Point ((markedShort (g₂ i) (g₃ i)).baseChange Ω))
    (ha : ∀ i z, (R i).S z ≠ 0 → ∃ h, (betti i).exp z = .some ((R i).X z) ((R i).Y z / 2) h)
    (hexp : ∀ i z, (betti i).exp z = uD i ((R i).projC z))
    (hcD : ∀ i a, uD i (restrictPoints (M i).A.variety (fieldTowerArrow L Ω ℂ) a) =
      complexPointEmbedding (markedShort (g₂ i) (g₃ i)) Ω (b i a))
    (hb : ∀ i (g : Ω ≃ₐ[L] Ω) z, b i (g • z) = g • b i z)
    (compat : ∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2, pivotRatios (M i).e 2 z hy = ![x,y,1]),

    motive (fun i => markedShort (g₂ i) (g₃ i)) betti) → motive W₀ z₀

theorem PairClassicalN6.real {S : Type} [Fintype S] [DecidableEq S]
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω] [Algebra L ℂ] [IsScalarTower L Ω ℂ]
    {u : Frame ℂ} {v : S → Frame ℂ} {W : Option S → WeierstrassCurve.Affine L}
    {z : ∀ i, CurveBetti (W i) Ω}
    (src : PairClassicalN6 u v W z) (hu : u.det ≠ 0) (he : ∀ i, u.det = (v i).det)
    (fw : ∀ (F : IntermediateField L Ω) [NumberField F], complexBallApproximation F) :
    ManyPairRealField z u v := by
  refine src (fun _ betti => ManyPairRealField betti u v) ?_
  intro M g₂ g₃ ell deg family R betti hper E hzeta hΛ hη hX hbase hS hXC hY uD b ha hexp hcD hb compat
  exact entry74Classical19 (L := L) (Ω := Ω) u v hu (fun i => (he i) ▸ hu) M g₂ g₃ deg family R betti hper E
      hzeta hΛ hη hX hbase fw hS hXC hY uD b ha hexp hcD hb compat
end Q484.JointCrystal
namespace Q484.Crystal
open scoped NumberField
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem pairRealPrimeN6 [IsAlgClosed k] (L₀ : Type) [Field L₀] [NumberField L₀] [Algebra L₀ ℂ] [Algebra L₀ K] [IsScalarTower ℚ L₀ K] (bar : L₀ ≃+* L₀) (hb : ∀ a, bar (bar a) = a) (w₀ : L₀) (hw : w₀^2 = -3) (hbar : bar w₀ = -w₀) (base : ∀ x : L₀, ∃ r s : ℚ, x = (r : L₀) + (s : L₀)*w₀) (flux : Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets) (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] {Base : Type} [Field Base] [NumberField Base] (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Module ℚ (E i)] [∀ i, IsScalarTower ℚ K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module ℚ (H i)] [∀ i, IsScalarTower ℚ K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) {D : Type} [Ring D] [Algebra ℚ D]
    (ρ : ∀ i, D →ₐ[ℚ] Module.End K (E i))
    (basis : κ → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (coeff : α → κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ i d j, e i (ρ i (basis d) ((e i).symm (b i j))) =
      ∑ a, algebraMap k K (coeff i d a j) • b i a)
    (L : ∀ i, Submodule K (E i)) (hL : ∀ i, L i = Submodule.span K {w i 0})
    (v : ∀ i, E i) (hv : ∀ i, v i ∈ L i) (hn : ∀ i, v i ≠ 0) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i) (ρ i d)
    (p ≠ 3 → ∀ t : Fin 2 → α, Function.Injective (cls ∘ curve ∘ t) →
      ∃ (A : D →+* Frame K) (X : Fin 2 → Frame K)
        (ref : WeierstrassCurve.Affine F)
        (betti : ∀ i : Option (Fin 2), CurveBetti (i.elim ref (curve ∘ t)) Ω)
        (A₀ : Frame ℂ) (U₀ : Fin 2 → Frame ℂ),
        Submodule.span K (Set.range A) = ⊤ ∧
        (∀ r, (X r).det = 1) ∧
        (∀ r d, X r * A d = N (t r) d * X r) ∧
        (∃ (M : Subring D) (j : D) (a b q : K),
          (∀ d : D, d ∈ Subring.closure (insert j (M : Set D))) ∧
          (∀ x ∈ M, A x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield) ∧
          a ≠ b ∧ A j * !![a,0;0,b] = !![b,0;0,a] * A j ∧
          q ∈ (⊥ : IntermediateField k K) ∧ q ≠ 0 ∧ A (j*j) = q • (1 : Frame K)) ∧
        (∃ hf : A₀.det ≠ 0, ManyPairJetOnly p place X A₀ U₀ hf ∧ PairClassicalN6 A₀ U₀ (fun i : Option (Fin 2) => i.elim ref (curve ∘ t)) betti) ∧
        (∀ i : Option (Fin 2), (i.elim ref (curve ∘ t)).IsElliptic) ∧
        (∃ i : F, i ^ 2 = -1) ∧
        (∀ M : IntermediateField F Ω, ∀ [NumberField M], Q484.Local.complexBallApproximation M) ∧
        (∀ᶠ l in cofinite, GoodPlace betti l) ∧
        (∀ r, A₀.det = (U₀ r).det)) →
    (p = 3 → ∃ (A : D →ₐ[ℚ] Frame K) (ζ j : D) (B : α → Frame K),
      ζ ^ 2 + ζ + 1 = 0 ∧ j * ζ = ζ ^ 2 * j ∧ j ^ 2 = -1 ∧

      (∀ i, (B i).det = 1) ∧ (∀ i x, B i * N i x = A x * B i) ∧
      let d := 2 * ζ + 1
      ∀ (C : Frame K) (A' : D →ₐ[ℚ] Frame K), C.det = 1 →
      (∀ x, A' x * C = C * A x) → A' d = !![algebraMap L₀ K w₀,0;0,-algebraMap L₀ K w₀] →
      ∀ a : K, a ≠ 0 → A' j = !![0,a^2;-(a^2)⁻¹,0] →
      let X := fun i => !![a⁻¹,0;0,a] * (C * B i)
      ∀ words : (∀ i, (X i).det = 1 ∧ ∀ l : List Bool,
        X i * N i (l.map (fun t => if t then j else d)).prod =
        (l.map (fun t => if t then !![(0:K),1;-1,0]
          else !![algebraMap L₀ K w₀,0;0,-algebraMap L₀ K w₀])).prod * X i),
      ∀ i, NeroFirstCopy.actualSingleN6 w₀ (fun _ : Fin 1 => (⟨X i,(words i).1⟩ : NeroSL K))) →
    let exceptional := {i | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b i).dualBasis j (e i (v i)) = c * algebraMap k K (a j)}
    ((cls ∘ curve) '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by


  intro N pair three
  refine pairJointPrimeN6 (Ω := Ω) k L₀ bar hb w₀ hw hbar base flux seed p place planes curve cls E H w b e ρ basis span coeff action L hL v hv hn ?_ three
  intro hp t ht
  obtain ⟨A,X,ref,betti,A₀,U₀,spanA,det,inter,cm,⟨hf,jet,field⟩,rest⟩ := pair hp t ht
  exact ⟨A,X,ref,betti,A₀,U₀,spanA,det,inter,cm,⟨hf,jet,field.real hf rest.2.2.2.2 rest.2.2.1⟩,rest⟩

#print axioms pairRealPrimeN6
end Q484.Crystal


