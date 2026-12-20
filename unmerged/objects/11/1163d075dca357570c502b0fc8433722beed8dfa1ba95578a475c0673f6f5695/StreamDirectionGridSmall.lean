import Q484.SingleCrystal.StreamDirectionGridLift
import Q484.SingleCrystal.StreamDirectionGridAnchor
import Q484.JointCrystal.ManyDirectionNodeTrue
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {K S I J : Type} [Field K] [NumberField K] {d D : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 ↪ MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D)


def streamDirectionSmallNode {L : ℕ} (hL : L ≤ D+1) (x : MarkParam I J → Fin L) : ManyNode S D :=
  fun i j => Fin.castLE hL (x (lift (i,j)))

theorem streamDirectionGrid_small {L : ℕ} (hL : L ≤ D+1)
    (x : MarkParam I J → Fin L) (ψ : K →+* ℂ) :
    let y := streamDirectionSmallNode lift hL x
    (fun i => ψ (eval (fun j => gridNode K (x j)) ((streamDirectionGrid h lift r p a K).coeff i))) =
      fun i => polyH (2*r) (tensorPower (2*r)) (manyJetBlock (manyNodeMatrix ℂ y))
        (manyJetBlock (manyNodeMatrix ℂ a)) (manyDirection S ℂ)
        (manyGridValue p y) (manyGridValue p a) (h ∘ i) := by
  intro y
  refine streamDirectionGrid_eval h lift r p a y _ ?_ ψ
  intro j
  simp [manyNaturalPoint,y,streamDirectionSmallNode,gridNode]

theorem streamDirectionGrid_small_bound {L precision L₀ exponent : ℕ}
    (hp : 0 < precision) (hL : L ≤ precision^L₀) (he : L₀ ≤ exponent) :
    L ≤ precision^exponent + 1 :=
  hL.trans ((Nat.pow_le_pow_right hp he).trans (Nat.le_succ _))

#print axioms streamDirectionGrid_small
#print axioms streamDirectionGrid_small_bound
end Q484.CompareFull
