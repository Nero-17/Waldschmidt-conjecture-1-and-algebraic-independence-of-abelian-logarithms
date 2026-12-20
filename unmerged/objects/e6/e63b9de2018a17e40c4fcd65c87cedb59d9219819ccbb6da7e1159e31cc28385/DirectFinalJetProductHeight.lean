import Q484.SignedFull.DirectFinalJetPolyHeight
import Q484.SignedFull.DirectFinalJetSignedSlot
import Q484.MixedFull.ProductJetEnvelope
import Q484.Local.EnvelopeIdeal

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal Q484.Arch Q484.Tensor
noncomputable section
set_option maxHeartbeats 600000
variable {Y U F : Type} [Field F] [DecidableEq Y]

variable {ι I J₀ C₀ : Type} [NumberField F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (f : U → MvPolynomial (ι × Fin 3) F)


def finalJetPrice (V T : Type) [Fintype V] [Fintype T] (n J d : ℕ) (H G R : ℝ) :=
  zeroWordHeight ((T × Fin 3) ⊕ V) n J d 4 H G + R * ↑(d + J*4) +
    Real.log (((↑(d + J*4) : ℝ) + 1)^Fintype.card ((T × Fin 3) ⊕ V))

theorem finalJetProduct_height (J : ℕ) {d : ℕ} {H G R : ℝ}
    (hd : ∀ u, (f u).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ u m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u)).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R) :
    jointEnvelope (K := F) (fun a => ∃ u i j m, (productJet J (fun y k =>
      finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u) k) i j).coeff m = a)
      (finalJetPrice (FinalParam I J₀ C₀) ι n J d H G R) := by
  apply jointWithZero (finalJetPolynomial_height curve u₀ n₀ row col χ q₀ label e c z f
    (J:=J) hd hχ hq hf hw hz)
  rintro _ ⟨u,i,j,m,rfl⟩
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  by_cases he : i.2 = (1 : Equiv.Perm Y) j.2 ∧ j.1.val ≤ i.1.val
  · rw [if_pos he]
    right
    have hk : (∑ t, (i.1.val - j.1.val) t) ≤ J :=
      (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans
        ((Nat.le_succ _).trans i.1.property)
    exact ⟨j.2,u,⟨_,(mem_discIndices _ _ _).mpr hk⟩,m,rfl⟩
  · left; rw [if_neg he]; simp

theorem finalJetSigned_ideal (L J : ℕ) {d : ℕ} {H G R : ℝ}
    (hd : ∀ u, (f u).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ u m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u)).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ finalJetPrice (FinalParam I J₀ C₀) ι n J d H G R ∧
      ∀ u i j, gridIdealClear D (rename signedSlot (finalJetTranslate L (productJet J (fun y k =>
        finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u) k) i j))) := by
  obtain ⟨D,hD,hcost,clear⟩ := (finalJetProduct_height curve u₀ n₀ row col χ q₀ label e c
    z f J hd hχ hq hf hw hz).ideal
  refine ⟨D,hD,hcost,fun u i j => finalJetSigned_integral ?_⟩
  exact fun m => clear _ ⟨u,i,j,m,rfl⟩

#print axioms finalJetProduct_height
#print axioms finalJetSigned_ideal
end
end Q484.Signed.Direct
