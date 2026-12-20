import Q484.HeightFull.MarkedReceiveDisk
import Q484.JointCrystal.CurveBoxChartPoints
namespace Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.HeightDisk Q484.Crystal WeierstrassCurve.Affine Finset
open scoped Classical
set_option maxHeartbeats 2200000
variable {L F V B Cp : Type} [Field L] [Field F] [CharZero F] [Algebra L F]
    [DecidableEq F] [AddCommGroup B] [NontriviallyNormedField Cp] [CharZero Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp]
theorem manyNodeReceiveDisk (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (g₂ g₃ : L) (σ : V → F →+* Cp) (aff : B →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (a3 : ∀ v, ‖σ v M.a₃‖ ≤ 1) (a4 : ∀ v, ‖σ v M.a₄‖ ≤ 1)
    (a6 : ∀ v, ‖σ v M.a₆‖ ≤ 1)
    {N : ℕ} [NeZero N] (cop : ¬p ∣ N)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (v : V) (Y : B)
    (window : Finset B) (e : Equiv.Perm (Fin 2 → ZMod N)) :
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ window.card ∧
      ∀ z ∉ bad, ∀ a ∈ window, Y + curveBoxTorsion β (e z) + a ≠ 0 ∧
        ‖σ v (gridAffineX (markedShort g₂ g₃) (aff (Y + curveBoxTorsion β (e z) + a)))‖ ≤ (p:ℝ)^12 := by
  obtain ⟨disk,mem,free⟩ := markedReceiveDisk p g₂ g₃ σ aff inj M h1 h2 h3 h4 h6 a1 a2 a3 a4 a6
  let f := (jetPointMap M (σ v)).comp
        ((gridModelEquiv M.toAffine ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff)
  let H := (disk v).comap f
  let T := fun z => curveBoxTorsion β (e z)
  let cut := fun a => univ.filter fun z => Y + T z + a ∈ H
  have one (a : B) : (cut a).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu w hw
    apply e.injective
    apply curveBoxTorsion_injective β
    apply sub_eq_zero.mp
    apply free N cop v
    · have h := H.sub_mem (show Y + T u + a ∈ H from (mem_filter.mp hu).2)
        (show Y + T w + a ∈ H from (mem_filter.mp hw).2)
      rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub] at h
      exact h
    · have kill (z : Fin 2 → ZMod N) : N • curveBoxTorsion β z = 0 :=
        (β.symm (z 0,z 1)).property
      rw [smul_sub,kill,kill,sub_zero]
  refine ⟨window.biUnion cut,card_biUnion_le.trans ((sum_le_sum (fun a _ => one a)).trans
    (by simp)),?_⟩
  intro z hz a ha
  let U := Y + T z + a
  have out : U ∉ H := fun h => hz (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  refine ⟨fun h => out (by rw [show U = 0 from h]; exact H.zero_mem),?_⟩
  apply le_of_not_gt
  intro h
  apply out
  apply (mem v (f U)).mpr
  have ht : (p:ℝ)^12 ≤ ‖affineCoords (M.map (σ v)).toAffine (f U) false‖ :=
    (gridTargetThreshold (markedShort g₂ g₃) M (σ v) h1 h2 h3 h4 h6 p (a1 v) (a2 v) (aff U)).mp h.le
  generalize f U = P at ht ⊢
  cases P with
  | zero => exact Or.inl rfl
  | some x y hxy => exact Or.inr ⟨x,y,hxy,rfl,ht⟩
#print axioms manyNodeReceiveDisk
end Q484.JointCrystal

