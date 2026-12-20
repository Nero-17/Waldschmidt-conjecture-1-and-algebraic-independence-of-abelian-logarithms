import Q484.HeightFull.ChosenIdealOdd
import Q484.SignedFull.DirectIdealUnion
import Q484.SignedFull.DirectIdealOrbit

namespace Q484.HeightGrid.Direct
open Q484.Smooth Q484.Local NumberField MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor
open scoped Classical
variable {F V X S Places I J Y Z : Type} [Field F] [NumberField F] [Fintype X]

theorem chosen_ideal_orbit (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (raw : S → Matrix X X F) (U : Matrix X X F)
    (repl : Places → S → Matrix X X (MvPolynomial V F))
    {H : ℝ}
    (env : jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨
      ∃ v u i j m₀, (repl v u i j).coeff m₀ = z) H)
    (T : Finset ℕ)
    (r bits : ℕ) (w : Z → ℕ → F) (corr : Z → Matrix X X F)
    (out : Matrix Y X F) (input : Matrix X Y F)
    (hw : ∀ t j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t j))
    (hc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (corr t i j))
    (ho : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j)) :

    let letters := fun v u => (repl v u).map (chartSubstitution row col scale idx)
    let left : Word I J r → Matrix Y X F := fun b => if b = (fun _ => .scalar) then out else 0
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D / Real.log 2 ≤ H / Real.log 2 + 2*(bits:ℝ) ∧
    (∀ v t i j, gridIdealClear D (letters v t i j)) ∧
    (∀ t j, j ∈ T → IdealClears D (w t j)) ∧
    (∀ t i j, IdealClears D (corr t i j)) ∧
    (∀ b i j, IdealClears D (left b i j)) ∧
    (∀ i j, IdealClears D (input i j)) := by
  intro letters left
  obtain ⟨D,hD,hcost,hletters,_⟩ := chosen_ideal_odd row col scale idx raw U repl env
  obtain ⟨hne,hlog,hwE,hcE,hoE,hiE⟩ :=
    Q484.Signed.Direct.orbitIdeal (I:=I) (J:=J) r bits w corr out input hw hc ho hi
  obtain ⟨hd,hprice,rest⟩ := directIdealUnion letters w corr T left input hletters
    (fun t j _ => hwE t j) hcE hoE hiE hD hne
  refine ⟨_,hd,?_,rest⟩
  rw [hprice,hlog]
  exact add_le_add_left (div_le_div_of_nonneg_right hcost (Real.log_nonneg (by norm_num))) _

#print axioms chosen_ideal_orbit
end Q484.HeightGrid.Direct
