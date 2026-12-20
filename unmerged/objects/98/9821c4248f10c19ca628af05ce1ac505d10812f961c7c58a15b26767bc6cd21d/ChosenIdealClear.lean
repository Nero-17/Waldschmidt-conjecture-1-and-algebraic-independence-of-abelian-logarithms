import Q484.Local.EnvelopeIdeal
import Q484.Smooth.StationDen
import Q484.SignedFull.MarkedFamilyShift
import Q484.MixedFull.RightGrid

namespace Q484.HeightGrid
open Q484.Smooth Q484.Local Q484.Mixed NumberField MvPolynomial
variable {F V : Type} [Field F] [NumberField F]

def gridIdealClear (D : Ideal (𝓞 F)) (p : MvPolynomial V F) : Prop :=
  ∀ m, IdealClears D (p.coeff m)

open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor
variable {D E L : Ideal (𝓞 F)} {p : MvPolynomial V F}

theorem gridIdealClear.integralLift (hp : gridIdealClear D p) {a : 𝓞 F} (ha : a ∈ D) :
    ∃ b : MvPolynomial V (𝓞 F), C (algebraMap (𝓞 F) F a) * p =
      MvPolynomial.map (algebraMap (𝓞 F) F) b := by
  classical
  choose c hc using fun m => hp m a ha
  refine ⟨∑ m ∈ p.support, monomial m (c m), ?_⟩
  conv_lhs => rw [p.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, C_mul_monomial, hc]

theorem gridIdealClear.chart {I J : Type} (row col : J → I) (scale : ℕ)
    (u : V → Option (MarkIndex I J)) (hp : gridIdealClear D p) :
    gridIdealClear D (chartSubstitution row col scale u p) := by
  intro m a ha
  let φ := algebraMap (𝓞 F) F
  let Z := chartArgument row col scale (X : MarkParam I J → MvPolynomial (MarkParam I J) F) ∘ u
  let Z₀ := chartArgument row col scale (X : MarkParam I J → MvPolynomial (MarkParam I J) (𝓞 F)) ∘ u
  have commute (b : MvPolynomial V (𝓞 F)) :
      aeval Z (MvPolynomial.map φ b) = MvPolynomial.map φ (aeval Z₀ b) := by
    induction b using MvPolynomial.induction_on with
    | C a => simp [aeval_C]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_X,map_mul,aeval_X,hp,map_mul,aeval_X,map_mul]
      congr 1
      unfold Z Z₀
      simp only [Function.comp_apply,chartArgument_map]
      congr 1
      funext j
      exact (map_X φ j).symm

  obtain ⟨b,hb⟩ := hp.integralLift ha
  refine ⟨(aeval Z₀ b).coeff m, ?_⟩
  change φ a * (aeval Z p).coeff m = φ ((aeval Z₀ b).coeff m)
  rw [← coeff_C_mul, ← coeff_map, ← commute, ← hb, map_mul, aeval_C]
  rfl

theorem gridIdealClear.rightGrid {X : Type} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (raw : Matrix X X (MvPolynomial V F)) (corr lift : Matrix X X F)
    (hp : ∀ i j, gridIdealClear D (raw i j))
    (hc : ∀ i j, IdealClears E (corr i j)) (hl : ∀ i j, IdealClears L (lift i j))
    (i j : X) : gridIdealClear (D*E*L) (Q484.Mixed.rightGrid π raw corr lift i j) := by
  classical
  intro m
  rw [Q484.Mixed.rightGrid, Matrix.add_apply, MvPolynomial.coeff_add, Matrix.mul_apply, coeff_sum, Matrix.map_apply]
  refine IdealClears.add ((IdealClears.sum ?_).restrict Ideal.mul_le_left) ?_
  · intro k _
    rw [Matrix.map_apply, mul_comm _ (C _), MvPolynomial.coeff_C_mul, mul_comm (waveShear π corr k j)]
    exact (hp (π i) (π k) m).mul (hc (π k) (π j))
  · rw [coeff_C]
    split
    · exact (hl i j).restrict Ideal.mul_le_right
    · exact fun _ _ => ⟨0, by simp⟩

end Q484.HeightGrid





