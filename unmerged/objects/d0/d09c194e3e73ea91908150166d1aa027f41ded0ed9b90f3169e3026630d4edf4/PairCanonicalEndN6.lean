import Q484.Crystal.ExceptionPairEmbeddedN6
import Q484.Crystal.ExceptionKernelChart
import Q484.JointCrystal.ManyPairCanonicalKernel
open NumberField
set_option maxHeartbeats 3500000
namespace Q484.Crystal
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem pairCanonicalEndN6 [IsAlgClosed k] (L₀ : Type) [Field L₀] [CharZero L₀] [Algebra L₀ ℂ] [Algebra L₀ K] [IsScalarTower ℚ L₀ K] (bar : L₀ ≃+* L₀) (hb : ∀ a, bar (bar a) = a) (w₀ : L₀) (hw : w₀^2 = -3) (hbar : bar w₀ = -w₀) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] {Base : Type} [Field Base] [NumberField Base] (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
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
      ∃ (A : D → Frame K) (X : Fin 2 → Frame K) (c : K)
        (ref : WeierstrassCurve.Affine F)
        (betti : ∀ i : Option (Fin 2), CurveBetti (i.elim ref (curve ∘ t)) Ω)
        (A₀ : Frame ℂ) (U₀ : Fin 2 → Frame ℂ),
        Submodule.span K (Set.range A) = ⊤ ∧
        (∀ r, (X r).det = 1) ∧
        (∀ r d, X r * A d = N (t r) d * X r) ∧
        (∀ d i j, A d i j ∈ IntermediateField.adjoin k {c}) ∧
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
      ∀ i, NeroFirstCopy.normReadN6 bar w₀ (fun _ : Fin 1 => (⟨X i,(words i).1⟩ : NeroSL K))) →
    let exceptional := {i | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b i).dualBasis j (e i (v i)) = c * algebraMap k K (a j)}
    ((cls ∘ curve) '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by

  intro N pair three
  by_cases hp : p = 3
  · exact exceptionPairEmbeddedN6 (Ω := Ω) k L₀ bar hb w₀ hw hbar p curve cls E H w b e ρ basis span coeff action L hL v hv hn (fun h => (h hp).elim) three
  refine exceptionTwoCommonN6 k p curve cls E H w b e ρ basis span coeff action L hL v hv hn ?_ (fun h => (hp h).elim)
  intro h t ht
  obtain ⟨A,X,c,ref,betti,A₀,U₀,spanA,detX,inter,memA,⟨hf,data⟩,ell,imag,fw,hg,he⟩ := pair h t ht
  let order : Fin (3 * 2) ≃ Fin 2 × Fin 3 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod])
  have free := exceptionKernelChart k X (data.kernel he ell imag fw hg planes detX k)
  let P := periodField k (endoEntries (N ∘ t)) Finset.univ
  let R := IntermediateField.adjoin k {c}
  have hm (r : Fin 2) (d : D) (i j : Fin 2) : N (t r) d i j ∈ P := by
    apply IntermediateField.subset_adjoin k _
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ⟨(d,i,j),rfl⟩⟩⟩
  let pick := chartIndex (fun _ : Fin 2 => true) ∘ order
  have low := cmReferenceLower (P ⊔ R) A (N ∘ t)
    (fun r d i j => (show P ≤ P ⊔ R from le_sup_left) (hm r d i j))
    spanA X detX inter (fun u => ((pick u).1,(pick u).2.2,(pick u).2.1))
    (free.comp order order.injective)
    (fun d i j => (show R ≤ P ⊔ R from le_sup_right) (memA d i j))
  simpa [P] using cmReferenceCost P c (s := 2) low

#print axioms pairCanonicalEndN6
end Q484.Crystal
