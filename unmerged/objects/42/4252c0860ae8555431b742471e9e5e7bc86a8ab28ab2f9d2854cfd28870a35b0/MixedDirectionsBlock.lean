import Q484.ChartPhysical.MixedDirections
import Q484.ReceivingFull.MixedCoord
import Q484.ReceivingFull.MixedRename

namespace Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.FourierCut Q484.Main Q484.ReceivingFull Q484.Stopping Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {n dim l : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

def mixedDirectionIndex : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim) :=
  ιe.trans ((Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr e.symm (Equiv.prodCongr e.symm e.symm))).trans targetBlock.symm)

theorem mixedDirectionIndex_mark :
    (mixedDirectionIndex e ιe).symm (.inl ()) = ιe.symm (.inl ()) := rfl

theorem mixedDirectionIndex_none (i : Fin dim) :
    shiftBlock (mixedDirectionIndex e ιe) none i = ιe.symm (.inr (.inl (e i))) := rfl

theorem mixedDirectionIndex_some (j i : Fin dim) :
    shiftBlock (mixedDirectionIndex e ιe) (some j) i =
      ιe.symm (.inr (.inr (e i,e j))) := rfl

theorem mixedDirectionBlock_none (i : Fin n) :
    mixedBlock e (mixedDirectionIndex e ιe) none i = ιe.symm (.inr (.inl (.inl i))) := by
  change shiftBlock _ none (e.symm (.inl i)) = _
  rw [mixedDirectionIndex_none,Equiv.apply_symm_apply]

theorem mixedDirectionBlock_some (j : Fin dim) (i : Fin n) :
    mixedBlock e (mixedDirectionIndex e ιe) (some j) i =
      ιe.symm (.inr (.inr (.inl i,e j))) := by
  change shiftBlock _ (some j) (e.symm (.inl i)) = _
  rw [mixedDirectionIndex_some,Equiv.apply_symm_apply]

variable [Fintype T] [DecidableEq T]

theorem mixedDirectionBlock (Ψ : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n ⊕ T → ℂ) (ξ : Fin l → ℂ) :
    let h := mixedDirectionIndex e ιe
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z).submatrix ιe ιe)ᵀ
    let v := ∑ i, ξ i • symbolDirections M i
    v (h.symm (.inl ())) = ξ (h.symm (.inl ())) ∧
    ∀ j : Option (Fin dim), v ∘ mixedBlock e h j =
      Ψ *ᵥ ((ξ ∘ mixedBlock e h j) -
        if j = none then ξ (h.symm (.inl ())) • (fun u => z (.inl u)) else 0) := by
  intro h M v
  obtain ⟨ha,hb,_,hc,_⟩ := mixedDirections ιe Ψ z ξ
  refine ⟨ha,?_⟩
  intro j
  funext i
  cases j with
  | none =>
    simpa only [h,M,v,Function.comp_apply,mixedDirectionIndex_mark,mixedDirectionBlock_none,
      if_true,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct] using hb i
  | some j =>
    simpa only [h,M,v,Function.comp_apply,mixedDirectionBlock_some,
      if_neg (by simp : some j ≠ none),sub_zero,Matrix.mulVec,dotProduct] using hc (e j) i

theorem mixedDirectionLift {V : Type} [AddCommGroup V] [Module ℂ V]
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (z : Fin n ⊕ T → ℂ) (ξ : Fin l → ℂ) :
    let h := mixedDirectionIndex e ιe
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z).submatrix ιe ιe)ᵀ
    let v := ∑ i, ξ i • symbolDirections M i
    ∀ j : Option (Fin dim), t (basis (v ∘ mixedBlock e h j)) =
      (ξ ∘ mixedBlock e h j) -
        if j = none then ξ (h.symm (.inl ())) • (fun u => z (.inl u)) else 0 := by
  intro h Ψ M v j
  have hv : v ∘ mixedBlock e h j = Ψ *ᵥ ((ξ ∘ mixedBlock e h j) -
      if j = none then ξ (h.symm (.inl ())) • (fun u => z (.inl u)) else 0) :=
    (mixedDirectionBlock e ιe Ψ z ξ).2 j
  rw [hv]
  unfold Ψ
  rw [LinearMap.toMatrix'_mulVec]
  exact (basis.trans t).apply_symm_apply _

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.mixedDirectionBlock
#print axioms Q484.ChartPhysical.mixedDirectionLift

