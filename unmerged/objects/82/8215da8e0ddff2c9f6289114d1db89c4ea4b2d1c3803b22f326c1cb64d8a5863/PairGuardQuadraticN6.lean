import Q484.Crystal.PairGuardEndN6
import Q484.Crystal.ExceptionNeroFirstQuadratic

namespace Q484.Crystal
open scoped NumberField
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem pairGuardQuadraticN6 [IsAlgClosed k] (flux : Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets) (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] [Algebra F K] (root : F) (hroot : root^2 = -3) {Base : Type} [Field Base] [NumberField Base]  (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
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
    let L₀ := IntermediateField.adjoin ℚ ({root} : Set F)
    letI : Algebra L₀ ℂ := ((algebraMap F ℂ).comp (algebraMap L₀ F)).toAlgebra
    letI : Algebra L₀ K := ((algebraMap F K).comp (algebraMap L₀ F)).toAlgebra
    let w₀ : L₀ := ⟨root, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton root)⟩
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
        (∃ hf : A₀.det ≠ 0, PairGuardStreamN6 F p place X A₀ U₀ hf ∧ PairClassicalN6 A₀ U₀ (fun i : Option (Fin 2) => i.elim ref (curve ∘ t)) betti) ∧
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


  intro L₀ w₀ N pair three
  letI : Algebra L₀ ℂ := ((algebraMap F ℂ).comp (algebraMap L₀ F)).toAlgebra
  letI : Algebra L₀ K := ((algebraMap F K).comp (algebraMap L₀ F)).toAlgebra
  obtain ⟨nf,u,bar,eq,hb,hbar,hw,base⟩ := NeroFirstCopy.firstQuadratic root hroot
  letI : NumberField L₀ := nf
  letI : IsScalarTower ℚ L₀ K := by
    constructor
    intro q x y
    have h := DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ K)
      ((algebraMap L₀ K).comp (algebraMap ℚ L₀))) q
    change algebraMap ℚ K q = algebraMap L₀ K (algebraMap ℚ L₀ q) at h
    rw [Algebra.smul_def q x, Algebra.smul_def q (x • y), h]
    change algebraMap L₀ K (algebraMap ℚ L₀ q * x) * y =
      algebraMap L₀ K (algebraMap ℚ L₀ q) * (algebraMap L₀ K x * y)
    rw [map_mul, mul_assoc]
  have he : u = w₀ := Subtype.ext eq
  subst u
  exact pairGuardEndN6 (Ω := Ω) k L₀ bar hb w₀ hw hbar base flux seed p place planes curve cls
    E H w b e ρ basis span coeff action L hL v hv hn pair three

#print axioms pairGuardQuadraticN6
end Q484.Crystal










