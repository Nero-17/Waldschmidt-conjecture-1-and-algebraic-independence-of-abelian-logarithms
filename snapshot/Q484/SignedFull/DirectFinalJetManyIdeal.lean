import Q484.SignedFull.DirectFinalJetProductHeight
import Q484.SignedFull.DirectFinalJetExtraIdeal

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal Q484.Arch Q484.Tensor
noncomputable section
set_option maxHeartbeats 700000
variable {Y U F : Type} [Field F] [NumberField F] [DecidableEq Y]

theorem productJet_clear {n J : ℕ} {V : Type} {D : Ideal (𝓞 F)}
    (P : Y → (Fin n → ℕ) → MvPolynomial V F)
    (h : ∀ y k, (∑ t, k t) ≤ J → gridIdealClear D (P y k))
    (i j : JetIndex n J × Y) : gridIdealClear D (productJet J P i j) := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  have aux (p : Prop) [Decidable p] :
      gridIdealClear D (if p then P j.2 (i.1.val-j.1.val) else 0) := by
    split
    · exact h _ _ ((Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans
        ((Nat.le_succ _).trans i.1.property))
    · exact gridIdealClear.zero _
  exact aux _


variable {ι I J₀ C₀ : Type} [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (f : U → MvPolynomial (ι × Fin 3) F)


theorem finalJetMany_ideal (L J : ℕ) {d : ℕ} {H G R : ℝ}
    (hd : ∀ u, (f u).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ u m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u)).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R)

    {D E : Ideal (𝓞 F)} (hχD : ∀ i, gridIdealClear D (χ i))
    (hqD : ∀ i, gridIdealClear D (q₀ i))
    (scalar : U → Y → 𝓞 F) (power : U → ℕ) (expo : U → J₀ → ℤ)
    (tor : U → Y → J₀ → Fˣ)
    (htor : ∀ u y, IdealClears E (∏ t, (tor u y t : F)^expo u t)) :
    ∃ B : Ideal (𝓞 F), B ≠ ⊥ ∧
      normalizedLogNorm B ≤ finalJetPrice (FinalParam I J₀ C₀) ι n J d H G R ∧
      ∀ u i j, gridIdealClear (B * (E * (D ^ J * factorialIdeal J)))
        (rename signedSlot (finalJetTranslate L (productJet J (fun y =>
          jetConvolution (fun m => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u) m)
            (finalJetExtra e (algebraMap (𝓞 F) F (scalar u y)) (power u)
              (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u) (tor u y)))) i j))) := by
  obtain ⟨B,hB,hcost,clear⟩ := (finalJetPolynomial_height curve u₀ n₀ row col χ q₀ label e c
    z f (J:=J) hd hχ hq hf hw hz).ideal
  refine ⟨B,hB,hcost,fun u i j => finalJetSigned_integral (productJet_clear _ ?_ i j)⟩
  intro y k hk
  refine jetConvolution_ideal ?_ ?_
  · intro l hl m
    have h : (∑ t, l t) ≤ J := (Finset.sum_le_sum fun t _ => hl t).trans hk
    exact clear _ ⟨y,u,⟨l,(mem_discIndices _ _ _).mpr h⟩,m,rfl⟩
  · intro l hl
    exact finalJetExtra_torus_clear curve u₀ n₀ row col χ q₀ e (expo u) hχD hqD
      (scalar u y) (power u) (tor u y) l (htor u y) ((Finset.sum_le_sum fun t _ => hl t).trans hk)

#print axioms finalJetMany_ideal
end
end Q484.Signed.Direct
