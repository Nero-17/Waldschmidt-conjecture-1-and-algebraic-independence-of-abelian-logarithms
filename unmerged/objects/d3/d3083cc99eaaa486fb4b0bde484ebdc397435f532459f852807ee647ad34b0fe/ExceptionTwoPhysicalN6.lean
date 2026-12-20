import Q484.Crystal.ExceptionTwoEndN6
import Q484.Crystal.ExceptionTwoRepN6
import Q484.Crystal.ExceptionTwoWordsN6
import Q484.Crystal.ExceptionTwoNormalizeN6
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionTwoPhysicalN6 [DecidableEq α] (p : ℕ) {F : Type} [Field F] (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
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
      (6 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries (N ∘ t)) Finset.univ) + 1) →
    (p = 3 → ∀ i, ∃ (B : Frame K) (d j : D) (z u : k) (a c : K),
      B.det = 1 ∧ z ≠ u ∧ a ≠ 0 ∧ c = a^2 ∧
      B * N i d = !![algebraMap k K z,0;0,algebraMap k K u] * B ∧
      B * N i j = !![0,c;-c⁻¹,0] * B ∧
      let X := !![a⁻¹,0;0,a] * B
      (∀ l : List Bool, X * N i (l.map (fun t => if t then j else d)).prod =
        (l.map (fun t => if t then !![(0:K),1;-1,0]
          else !![algebraMap k K z,0;0,algebraMap k K u])).prod * X) →
      ∀ f : MvPolynomial (Fin 1 × Fin 3) k, ∀ r : Fin 5 → ℕ,
        eval (neroEvenEntry (fun _ : Fin 1 => fiveShears (fun l => (r l : k)))) f ≠ 0 →
        aeval (neroEvenEntry (fun _ : Fin 1 => X)) f ≠ 0) →
    let exceptional := {i | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b i).dualBasis j (e i (v i)) = c * algebraMap k K (a j)}
    ((cls ∘ curve) '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by
  intro N pair single
  refine exceptionTwoEndN6 k p curve cls E H w b e ρ basis span coeff action L hL v hv hn pair ?_
  intro hp i
  obtain ⟨B,d,j,z,u,a,c,det,hne,ha,hc,hC,hJ,test⟩ := single hp i
  obtain ⟨hd,hx,hy⟩ := exceptionTwoNormalizeN6 B (N i d) (N i j) a c
    (algebraMap k K z) (algebraMap k K u) det ha hc hC hJ
  refine ⟨!![a⁻¹,0;0,a] * B,d,j,z,u,hd,hne,hx,hy,?_⟩
  exact test (exceptionTwoWordsN6 (exceptionTwoRepN6 (w i) (ρ i))
    (!![a⁻¹,0;0,a] * B) d j hx hy)

#print axioms exceptionTwoPhysicalN6
end Q484.Crystal
