import Q484.Crystal.ExceptionPairOriginN6
import Q484.Crystal.ExceptionTwoCommonN6
namespace Q484.Crystal
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionPairCommonN6 [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal F Ω] (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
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
        ManyFullWindowInput betti X A₀ U₀ ∧
        (∀ᶠ l in cofinite, GoodPlace betti l) ∧
        A₀.det ≠ 0 ∧ (∀ r, A₀.det = (U₀ r).det)) →
    (p = 3 → ∃ (A : D →ₐ[ℚ] Frame K) (d j : D) (z : k) (B : α → Frame K),
      j * j = -1 ∧ j * d = (-d) * j ∧ z ≠ -z ∧
      A d = !![algebraMap k K z,0;0,-algebraMap k K z] ∧
      (∀ i, (B i).det = 1) ∧ (∀ i x, B i * N i x = A x * B i) ∧
      ∀ a : K, a ≠ 0 → A j = !![0,a^2;-(a^2)⁻¹,0] →
      let X := fun i => !![a⁻¹,0;0,a] * B i
      (∀ i, (X i).det = 1 ∧ ∀ l : List Bool,
        X i * N i (l.map (fun t => if t then j else d)).prod =
        (l.map (fun t => if t then !![(0:K),1;-1,0]
          else !![algebraMap k K z,0;0,-algebraMap k K z])).prod * X i) →
      ∀ i, ∀ f : MvPolynomial (Fin 1 × Fin 3) k, ∀ r : Fin 5 → ℕ,
        eval (neroEvenEntry (fun _ : Fin 1 => fiveShears (fun l => (r l : k)))) f ≠ 0 →
        aeval (neroEvenEntry (fun _ : Fin 1 => X i)) f ≠ 0) →
    let exceptional := {i | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b i).dualBasis j (e i (v i)) = c * algebraMap k K (a j)}
    ((cls ∘ curve) '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by

  intro N pair three
  refine exceptionTwoCommonN6 k p curve cls E H w b e ρ basis span coeff action L hL v hv hn ?_ three
  intro hp t ht
  obtain ⟨A,X,c,ref,betti,A₀,U₀,spanA,detX,inter,memA,data,hg,hf,he⟩ := pair hp t ht
  exact exceptionPairOriginN6 k (N ∘ t) A spanA X detX inter data hg hf he c memA

#print axioms exceptionPairCommonN6
end Q484.Crystal
