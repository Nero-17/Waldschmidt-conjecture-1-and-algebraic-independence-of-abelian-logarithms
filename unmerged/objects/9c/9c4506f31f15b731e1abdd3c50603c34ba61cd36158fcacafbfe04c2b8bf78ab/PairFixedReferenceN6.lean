import Q484.Crystal.PairFixedPhysicalN6
import Q484.Crystal.PairCMExpN6
import Q484.Crystal.PairCMLatticeEndN6
namespace Q484.Crystal
open scoped NumberField
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

set_option maxHeartbeats 2200000
open NeroFirstCopy Q484.MixedSlots
theorem pairFixedReferenceN6 [IsAlgClosed k] (flux : Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets) (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] [Algebra F K] (root : F) (hroot : root^2 = -3) {Base : Type} [Field Base] [NumberField Base]  (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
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
        (∃ hf : A₀.det ≠ 0, PairGuardStreamN6 F p place X A₀ U₀ hf ∧ PairClassicalN6 A₀ U₀ (fun i : Option (Fin 2) => i.elim ref (curve ∘ t)) betti) ∧
        (∀ i : Option (Fin 2), (i.elim ref (curve ∘ t)).IsElliptic) ∧
        (∃ i : F, i ^ 2 = -1) ∧
        (∀ M : IntermediateField F Ω, ∀ [NumberField M], Q484.Local.complexBallApproximation M) ∧
        (∀ᶠ l in cofinite, GoodPlace betti l) ∧
        (∀ r, A₀.det = (U₀ r).det)) →
    (p = 3 → ∃ (R : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K),
      ζ ^ 2 + ζ + 1 = 0 ∧ j * ζ = ζ ^ 2 * j ∧ j ^ 2 = -1 ∧
      (∀ i, (U i).det = 1) ∧ (∀ i x, U i * N i x = R x * U i) ∧
      R (2*ζ+1) = !![algebraMap F K root,0;0,-algebraMap F K root] ∧
      ∃ (W : Fin 3 → WeierstrassCurve.Affine F) (d : ∀ j, CurveBetti (W j) Ω)
        (hi : ∀ j, LinearIndependent ℝ ![(d j).Λ (1,0),(d j).Λ (0,1)])
        (i₀ : Fin 3) (u : ℂ), u^2+u+1 = 0 ∧ algebraMap F ℂ root = 1+2*u ∧
      (∀ z, (d i₀).exp z = 0 → (d i₀).exp (u*z) = 0) ∧
      let P₀ := threeShiftPeriods d hi i₀
      ∀ i : α, let t : Finset α := {i}
      ∃ (r : Fin t.card ≃ ↥t) (δ : ℂ) (P : Fin t.card → Frame ℂ)
        (P' : Fin t.card × Fin 4 → Frame ℂ)
        (A : Fin t.card × Fin 4 → Frame F) (B : Fin t.card × Fin 4 → Frame ℚ)
,
        δ ≠ 0 ∧ (∀ l, (P l).det = δ) ∧ (∀ l, (A l).det = 1) ∧
        (∀ l, (B l).det = 1) ∧
        (∀ l, (A l).map (algebraMap F ℂ) * P l.1 = P' l * (B l).map (Rat.castHom ℂ)) ∧
        P₀.det = δ ∧
        ∀ a : K, a ≠ 0 → R j = !![0,a^2;-(a^2)⁻¹,0] →
        let X := fun l => !![a⁻¹,0;0,a] * U (r l)
        ∀ detX : ∀ l, (X l).det = 1,
        let L₀ := IntermediateField.adjoin ℚ ({root} : Set F)
        letI : Algebra L₀ K := ((algebraMap F K).comp (algebraMap L₀ F)).toAlgebra
        firstActualWindows (⟨root,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton root)⟩ : L₀)
          δ P' P₀ A B (algebraMap F K) (fun _ => a) (fun l => ⟨X l,detX l⟩)) →
    let exceptional := {i | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b i).dualBasis j (e i (v i)) = c * algebraMap k K (a j)}
    ((cls ∘ curve) '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by


  intro N pair three
  refine pairFixedPhysicalN6 (Ω := Ω) k flux seed p root hroot place planes curve cls
    E H w b e ρ basis span coeff action L hL v hv hn pair ?_
  intro hp
  obtain ⟨R,ζ,j,U,hζ,hj,hs,det,inter,diag,W,d,hi,i₀,u,hu,hw,stable,geom⟩ := three hp
  obtain ⟨f,hf⟩ := pairCMStableExpN6 (d i₀) u stable
  obtain ⟨T,_,hr⟩ := entry75CMLattice22 d hi i₀ u hu f hf
  let C := (1 + (2 : ℕ) • T).map (Int.castRingHom ℚ)
  have he : C.map (Rat.castHom ℂ) = (1 + (2 : ℕ) • T).map (Int.castRingHom ℂ) := by
    ext a b
    simp [C]
  refine ⟨R,ζ,j,U,hζ,hj,hs,det,inter,diag,?_⟩
  intro i
  obtain ⟨r,δ,P,P',A,B,hd,hP,hA,hB,hper,hP₀,avail⟩ := geom i
  refine ⟨r,δ,P,P',threeShiftPeriods d hi i₀,A,B,C,hd,hP,hA,hB,hper,hP₀,?_,avail⟩
  rw [he,hw]
  exact hr

#print axioms pairFixedReferenceN6
end Q484.Crystal
