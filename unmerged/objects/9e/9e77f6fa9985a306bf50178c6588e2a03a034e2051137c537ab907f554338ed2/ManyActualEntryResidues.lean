import Q484.JointCrystal.ManyArithmeticResidues

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout MvPolynomial NumberField
open scoped NumberField Classical
noncomputable section

variable {F I J V S E : Type} [NormedField E] [CharZero E]
    [Fintype S] [DecidableEq S] {N k : ℕ} [Field F] [NumberField F]

def manyWordEndpoint (U : I → J → Words S k → F) : Matrix I J F :=
  Matrix.of fun i j => ∑ w, U i j w * pureCoordinates (2*k) (manyDirection S F) w

def manyWordTerm (T : Ideal (𝓞 F) → I → J → Words S k → F)
    (Y : Words S k → MvPolynomial V F) (v : Ideal (𝓞 F)) : Matrix I J (MvPolynomial V F) :=
  Matrix.of fun i j => ∑ w, C (T v i j w) * Y w

theorem manyWordEntries (Bₚ : S → Frame E) (a₀ : ManyNode S N) (fp fa : E)
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (τ : ∀ v, K v →+* E)
    (U : I → J → Words S k → F) (T : Ideal (𝓞 F) → I → J → Words S k → F)
    (Y : Words S k → MvPolynomial V F) (x : ∀ v, V → K v) (B P : ℝ)
    (hy : ∀ v w, τ v (eval (x v) (MvPolynomial.map (σ v) (Y w))) = manyReceivingJet k Bₚ a₀ fp fa w)
    (he : ∀ v i j w, ‖τ v (σ v (U i j w)) - τ v (σ v (T v.val i j w))‖ ≤ (2 : ℝ)^(-30*P) * B) :
    ∀ v i j, ∃ a b : (Fin (2*k) → Letter S) → E,
      τ v (σ v (manyWordEndpoint U i j)) =
        ∑ w, a w * pureCoordinates (2*k) (manyDirection S E) w ∧
      τ v (eval (x v) (MvPolynomial.map (σ v) (manyWordTerm T Y v.val i j))) =
        ∑ w, b w * manyReceivingJet k Bₚ a₀ fp fa w ∧
      ∀ w, ‖a w - b w‖ ≤ (2 : ℝ)^(-30*P) * B := by
  intro v i j
  refine ⟨fun w => τ v (σ v (U i j w)),fun w => τ v (σ v (T v.val i j w)),?_,?_,he v i j⟩
  · simp [manyWordEndpoint,pureCoordinates,manyDirection,Matrix.one_apply,apply_ite]
  · simp only [manyWordTerm,Matrix.of_apply,map_sum,map_mul,map_C,eval_C,hy]

end
end Q484.JointCrystal
