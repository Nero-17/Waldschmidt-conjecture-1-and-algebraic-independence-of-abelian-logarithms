import Q484.CrystalFull.JointPhaseMarkSample
import Q484.Height.PeriodQuotient
import Q484.Height.ComplexTorsion

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Matrix
noncomputable section
set_option maxHeartbeats 1800000

variable {A C : Type} [AddCommGroup A] [AddCommGroup C] {N : ℕ} [NeZero N]
    (β : killedBy N A ≃+ ZMod N × ZMod N) (inc : A →+ C) (hi : Function.Injective inc)
    (e : (Fin 2 → ℂ) →+ C) (Λ : ℤ × ℤ →+ (Fin 2 → ℂ))
    (he : Function.Surjective e) (hl : Function.Injective Λ)
    (hk : ∀ v, e v = 0 ↔ ∃ z, Λ z = v)

def jointPeriodMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if j = 0 then Λ (1,0) i else Λ (0,1) i

include hi he hl hk in
theorem joint_mark_relabel :
    ∃ r : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N),
      ∀ j : Fin 2, inc (curveBoxTorsion (β.trans r) (Pi.single j 1)) =
        e (jointPeriodMatrix Λ *ᵥ (Pi.single j ((N : ℂ)⁻¹))) := by
  let hn : N ≠ 0 := NeZero.ne N
  let b := periodBasis e Λ he hl hk N hn
  let t := complexTorsionEquiv N hn inc hi (complexTorsion_card_of_basis N β hn)
    (complexTorsion_card_of_basis N b hn)
  refine ⟨β.symm.trans (t.trans b), ?_⟩
  intro j
  let v := ((Pi.single j (1 : ZMod N) : Fin 2 → ZMod N) 0,
            (Pi.single j (1 : ZMod N) : Fin 2 → ZMod N) 1)
  change inc (β.symm (β (t.symm (b.symm v)))).val = _
  rw [β.symm_apply_apply]
  have ht : inc (t.symm (b.symm v)).val = (b.symm v).val :=
    congrArg Subtype.val (t.apply_symm_apply (b.symm v))
  rw [ht]
  fin_cases j
  · have hv : v = (1,0) := by simp [v,Pi.single_apply]
    rw [hv,show (b.symm (1,0)).val = _ from periodBasis_symm_fst e Λ he hl hk N hn]
    congr 1
    funext i
    simp [jointPeriodMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.single_apply,
      Rat.smul_def,mul_comm]
  · have hv : v = (0,1) := by simp [v,Pi.single_apply]
    rw [hv,show (b.symm (0,1)).val = _ from periodBasis_symm_snd e Λ he hl hk N hn]
    congr 1
    funext i
    simp [jointPeriodMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.single_apply,
      Rat.smul_def,mul_comm]

include hi he hl hk in
theorem joint_mark_relabel_all :
    ∃ r : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N),
      ∀ v : Fin 2 → ZMod N, inc (curveBoxTorsion (β.trans r) v) =
        e (jointPeriodMatrix Λ *ᵥ (fun j => ((v j).val : ℂ) / N)) := by
  obtain ⟨r,hr⟩ := joint_mark_relabel β inc hi e Λ he hl hk
  exact ⟨r,joint_mark_period (β.trans r) inc e (jointPeriodMatrix Λ) hr⟩

theorem joint_mark_relabel_point (r : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N))
    (v : Fin 2 → ZMod N) :
    curveBoxTorsion (β.trans r) ![(r (v 0,v 1)).1,(r (v 0,v 1)).2] =
      curveBoxTorsion β v := by
  change (β.symm (r.symm (r (v 0,v 1)))).val = _
  rw [r.symm_apply_apply]
  rfl

end
end Q484.CrystalFull
