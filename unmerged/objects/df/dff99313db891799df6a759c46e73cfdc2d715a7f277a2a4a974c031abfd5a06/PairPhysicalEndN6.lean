import Q484.Crystal.PairCanonicalGeometricN6
import Q484.Crystal.ExceptionNeroFirstCMRead
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression

open Q484.MixedSlots Q484.Main Q484.Readout Q484.OneEquation Q484.Scales Filter MvPolynomial
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ


def actualSingleN6 {L K : Type} [Field L] [Field K] [Algebra L ℂ] [Algebra L K]
    (w₀ : L) (X : Fin 1 → NeroSL K) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F ℂ) (_ : Algebra L F)
    (_ : IsScalarTower L F ℂ)
    (δ : ℂ) (Ω : Fin 1 → M₂) (Ω' : Fin 1 × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin 1 × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin 1 × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (C : Matrix (Fin 2) (Fin 2) ℚ) (σ : F →+* K) (s : Fin 1 → K),
    δ ≠ 0 ∧ (∀ i, (Ω i).det = δ) ∧ (∀ l, (A l).det = 1) ∧ (∀ l, (B l).det = 1) ∧
    (∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ)) ∧
    C*C=(-3:ℚ) • 1 ∧ Ω₀.det = δ ∧
    !![algebraMap L ℂ w₀,0;0,-algebraMap L ℂ w₀] * Ω₀ = Ω₀ * C.map (Rat.castHom ℂ) ∧
    (∀ i, s i ≠ 0) ∧ (∀ z, σ (algebraMap L F z) = algebraMap L K z) ∧
    firstActualWindows w₀ δ Ω' Ω₀ A B σ s X

end Q484.Crystal.NeroFirstCopy

namespace Q484.Crystal
open scoped NumberField
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem pairPhysicalEndN6 [IsAlgClosed k] (L₀ : Type) [Field L₀] [NumberField L₀] [Algebra L₀ ℂ] [Algebra L₀ K] [IsScalarTower ℚ L₀ K] (bar : L₀ ≃+* L₀) (hb : ∀ a, bar (bar a) = a) (w₀ : L₀) (hw : w₀^2 = -3) (hbar : bar w₀ = -w₀) (base : ∀ x : L₀, ∃ r s : ℚ, x = (r : L₀) + (s : L₀)*w₀) (flux : Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets) (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] {Base : Type} [Field Base] [NumberField Base] (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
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
        (∃ hf : A₀.det ≠ 0, ManyPairCanonicalInput p place betti X A₀ U₀ hf) ∧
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
  refine pairCanonicalGeometricN6 (Ω := Ω) k L₀ bar hb w₀ hw hbar p place planes curve cls E H w b e ρ basis span coeff action L hL v hv hn pair ?_
  intro hp
  obtain ⟨A,ζ,j,B,hζ,hj,hs,det,inter,read⟩ := three hp
  refine ⟨A,ζ,j,B,hζ,hj,hs,det,inter,?_⟩
  intro d C R hC move diag a ha eq X words i
  obtain ⟨F',ff,nf,af,al,tower,δ,Ω₁,Ω',Ω₀,A₁,B₁,C₁,σ,s,hd,hΩ,hA,hB,period,hc,hΩ₀,cm,ns,compat,avail⟩ :=
    read C R hC move diag a ha eq words i
  exact NeroFirstCopy.firstCMRead bar hb w₀ hbar hw base δ hd Ω₁ Ω' Ω₀ A₁ B₁ hΩ hA hB period
    C₁ hc hΩ₀ cm σ s ns compat _ flux seed avail

#print axioms pairPhysicalEndN6
end Q484.Crystal

