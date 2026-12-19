import Q484.JointCrystal.ManyPairWordClear
import Q484.JointCrystal.ManyPairSymbolicExpand
import Q484.JointCrystal.ManyPairSymbolicJet

namespace Q484.JointCrystal
open Q484.Readout Q484.Smooth Q484.Mixed Q484.PositiveSection MvPolynomial Q484.HeightGrid
open scoped NumberField Classical
set_option maxHeartbeats 2000000
variable {F A V : Type} [Field F] [NumberField F] [Fintype A] {d : ℕ}

theorem manyPairFieldJet_clear (Z : Fin d → Fin d → MvPolynomial V F)
    (W : Fin d → A → MvPolynomial A F) (q : MvPolynomial A F)
    (x : A → F) (J D e : ℕ) (I B H : Ideal (𝓞 F))
    (hd : q.totalDegree ≤ D) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : ∀ m, IdealClears I (q.coeff m))
    (hw : ∀ i j m, IdealClears B ((W i j).coeff m))
    (hx : ∀ j, IdealClears H (x j))
    (hz : ∀ i j, gridIdealClear 1 (Z i j))
    (k : Fin d → ℕ) (hk : (∑ i,k i) ≤ J) :
    gridIdealClear (I * H^D * (B * H^e)^J * factorialIdeal J)
      (manyPairFieldJet Z W q x k) := by
  rw [manyPairFieldJet_expand,wordCoefficient]
  refine gridIdealClear.sum _ _ _ fun a _ => ?_
  split
  · refine gridIdealClear.sum _ _ _ fun b _ => ?_
    have hp := manyPairGridProd (E := (1 : Ideal (𝓞 F))) (fun i => Z (b i) (a i))
      (fun i => hz _ _)
    rw [one_pow] at hp
    have h := hp.mul (gridIdealClear.of_scalar
      (manyPairWordClear W q x J D e I B H hd he hq hw hx hk b))
    rw [one_mul] at h
    exact h
  · exact gridIdealClear.zero _

theorem manyPairSymbolicJet_clear {T P L U : Type} [Fintype T] [Fintype P]
    [Field L] [Algebra L F] (denom : T → P)
    (Z : Fin d → Fin d → MvPolynomial V F)
    (W : Fin d → T × P → MvPolynomial (T × P) F)
    (q : U → MvPolynomial (T × P) L) (point : T → P → F)
    (J D e : ℕ) (I B H : Ideal (𝓞 F))
    (hd : ∀ u, (q u).totalDegree ≤ D) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : ∀ u m, IdealClears I (algebraMap L F ((q u).coeff m)))
    (hw : ∀ i j m, IdealClears B ((W i j).coeff m))
    (hx : ∀ j : T × P, IdealClears H (point j.1 j.2 / point j.1 (denom j.1)))
    (hz : ∀ i j, gridIdealClear 1 (Z i j))
    (u : U) (k : Fin d → ℕ) (hk : (∑ i,k i) ≤ J) :
    gridIdealClear (I * H^D * (B * H^e)^J * factorialIdeal J)
      (manyPairSymbolicJet denom (manyPairField Z W) q point u k) := by
  unfold manyPairSymbolicJet
  split
  · rw [← map_map]
    refine manyPairFieldJet_clear Z W (MvPolynomial.map (algebraMap L F) (q u))
      (fun j => point j.1 j.2 / point j.1 (denom j.1)) J D e I B H ?_ he ?_ hw hx hz k hk
    · unfold MvPolynomial.totalDegree
      apply Finset.sup_le
      intro m hm
      apply le_trans _ (hd u)
      apply le_totalDegree
      rw [mem_support_iff,coeff_map] at hm
      exact mem_support_iff.mpr (fun h => hm (by rw [h,map_zero]))
    · intro m
      rw [coeff_map]
      exact hq u m
  · exact gridIdealClear.zero _

#print axioms manyPairFieldJet_clear
#print axioms manyPairSymbolicJet_clear
end Q484.JointCrystal
