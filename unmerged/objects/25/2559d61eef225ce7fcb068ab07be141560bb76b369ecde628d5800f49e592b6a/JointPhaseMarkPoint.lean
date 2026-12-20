import Q484.JointCrystal.CurveBoxChartBetti
import Q484.JointCrystal.CurveBoxMarkedFlow
import Q484.FourierCut.FamilyMap
import Q484.FourierCut.GridLift

namespace Q484.CrystalFull
open Matrix Q484.Height Q484.Crystal Q484.JointCrystal Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {A L : Type} [AddCommGroup A] [AddCommGroup L] {N : ℕ} [NeZero N]
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (ι : A →+ L) (e : (Fin 2 → ℂ) →+ L) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (ht : ∀ j : Fin 2, ι (curveBoxTorsion β (Pi.single j 1)) =
      e (Ω *ᵥ (Pi.single j ((N : ℂ)⁻¹))))

include ht in
theorem joint_mark_period (v : Fin 2 → ZMod N) :
    ι (curveBoxTorsion β v) = e (Ω *ᵥ (fun a => ((v a).val : ℂ) / N)) := by
  let T : (Fin 2 → ZMod N) →+ L := {
    toFun := fun w => ι (curveBoxTorsion β w)
    map_zero' := by
      change ι (β.symm 0).val = 0
      rw [map_zero]
      exact map_zero ι
    map_add' := by
      intro x y
      change ι (β.symm ((x 0,x 1) + (y 0,y 1))).val = _
      rw [map_add]
      exact map_add ι _ _ }
  have hv : v = ∑ j, (v j).val • (Pi.single j 1 : Fin 2 → ZMod N) := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · rw [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    · intro j _ hji
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hji),smul_zero]
    · simp
  have hw : (fun a => ((v a).val : ℂ) / N) =
      ∑ j, (v j).val • (Pi.single j ((N : ℂ)⁻¹) : Fin 2 → ℂ) := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · rw [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,div_eq_mul_inv]
    · intro j _ hji
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hji),smul_zero]
    · simp
  change T v = e (Matrix.toLin' Ω (fun a => ((v a).val : ℂ) / N))
  conv_lhs => rw [hv]
  rw [hw,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul,map_nsmul,map_nsmul]
  exact congrArg (fun a => (v j).val • a) (ht j)

variable {I : Type} [LinearOrder I] {d : ℕ}
    (h : Fin d ≃ Col I (PairIndex I))
    (Q : I → A) (b : I → Fin 2 → ℂ)
    (hq : ∀ i, ι (Q i) = e ((N : ℂ)⁻¹ • b i))

include ht hq in
theorem joint_mark_point (x : Fin d → ZMod N) (i : I) :
    let z := fun j => (gridPoint (torsionEquiv d N x) j : ℂ)
    ι (curveBoxMarkedPoint β Q i (x (h.symm .scalar)) (curveBoxPair h (.inl i) x)) =
      e (z (h.symm .scalar) • b i - Ω *ᵥ (fun j => z (h.symm (.log i j)))) := by
  intro z
  have hneg (v : Fin 2 → ZMod N) : curveBoxTorsion β (-v) = -curveBoxTorsion β v := by
    change (β.symm (-(v 0,v 1))).val = _
    rw [map_neg]
    rfl
  rw [curveBoxMarkedPoint,map_add,map_nsmul,hq,hneg,map_neg,
    joint_mark_period β ι e Ω ht,← map_nsmul,← sub_eq_add_neg,← map_sub]
  congr 1
  simp only [z, gridPoint, torsionEquiv, Equiv.coe_fn_mk, Complex.ofReal_div,
    Complex.ofReal_natCast,curveBoxPair,curveBoxColumn]
  rw [div_eq_mul_inv,mul_smul,Nat.cast_smul_eq_nsmul]

include ht hq in
theorem joint_mark_shift [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)
    (hu : Ω * U = (2 * Real.pi * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (x : Fin d → ZMod N) (z : Fin d → ℂ) (i : I) :
    let a := fun j => (gridPoint (torsionEquiv d N x) j : ℂ)
    let y := a + ∑ j, z j • symbolDirections (curveBoxBasis h U B m c) j
    e (y (h.symm .scalar) • b i - Ω *ᵥ (fun j => y (h.symm (.log i j)))) =
      ι (curveBoxMarkedPoint β Q i (x (h.symm .scalar)) (curveBoxPair h (.inl i) x)) +
      e (z (h.symm .scalar) • b i - B *ᵥ (fun j =>
        z (h.symm (.log i j)) + z (h.symm .scalar) * m (.inl (i,j)))) := by
  intro a y
  rw [joint_mark_point β ι e Ω ht h Q b hq,← map_add]
  congr 1
  have hlog : Ω *ᵥ (fun j => y (h.symm (.log i j))) =
      Ω *ᵥ (fun j => a (h.symm (.log i j))) +
        B *ᵥ (fun j => z (h.symm (.log i j)) + z (h.symm .scalar) * m (.inl (i,j))) := by
    simp only [y,curveBoxFlow]
    exact curveBoxPeriod_cancel Ω U hu _ _
  rw [hlog]
  unfold y
  rw [curveBoxFlow_scalar h U B m c hdet,add_smul]
  unfold a
  abel

include ht in
theorem joint_mark_decoded {Y D : Type} [AddCommGroup Y] [AddCommGroup D] [Fintype I]
    (P Q₀ : Y) (hQ : N • Q₀ = P)
    (t : killedBy N Y ≃+ TorsionCoords I N)
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
    (π : I → Y →+ A)
    (proj : ∀ (z : killedBy N Y) (i : I), π i z.val = (β.symm ((t z).1 i)).val)
    (hl : ∀ i, ι (π i Q₀) = e ((N : ℂ)⁻¹ • b i))
    (x : Fin d → ZMod N) (i : I) :
    let z := fun j => (gridPoint (torsionEquiv d N x) j : ℂ)
    ι (π i (curveModelMarked N P (curveModelDecode N P Q₀ hQ t β₀ β (x ∘ h.symm)).1)) =
      e (z (h.symm .scalar) • b i - Ω *ᵥ (fun j => z (h.symm (.log i j)))) := by
  rw [curveBoxDecode_marked P Q₀ hQ h t β₀ β π proj]
  exact joint_mark_point β ι e Ω ht h (fun j => π j Q₀) b hl x i

end
end Q484.CrystalFull
