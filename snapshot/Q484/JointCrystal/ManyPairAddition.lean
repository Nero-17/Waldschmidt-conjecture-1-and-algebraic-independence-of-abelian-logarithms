import Q484.SingleCrystal.ChainWindowFW
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical
open Filter Topology
open scoped Classical
set_option maxHeartbeats 2200000

private theorem pairZetaPrincipal {I : Type} {J : I → Type}
    (D : EllipticChart J) (P : FW.Periods) (Λ η : ℤ × ℤ →+ ℂ)
    (sigma : SigmaPeriods D.S Λ η) (period_eq : ∀ k, Λ k = FW.period P k)
    (zeros : ∀ z, D.S z = 0 → ∃ k, z = FW.period P k)
    (hX : D.X = FW.wp P) (hd : classicalZetaDerivative) (k : ℤ × ℤ) :
    Tendsto (fun t => (t - FW.period P k) * FW.zeta P t)
      (𝓝[≠] (FW.period P k)) (𝓝 1) := by
  have hz (j : ℤ × ℤ) : D.S (FW.period P j) = 0 := by
    obtain ⟨c,_,hc⟩ := sigma.shift j
    simpa only [zero_add,period_eq,sigma.zero,mul_zero] using hc 0
  have count : Set.Countable {w | D.S w = 0} := by
    apply (Set.countable_range (FW.period P)).mono
    intro w hw
    obtain ⟨j,hj⟩ := zeros w hw
    exact ⟨j,hj.symm⟩
  have ho : IsOpen {w | D.S w = 0}ᶜ :=
    (isClosed_eq D.hd.continuous continuous_const).isOpen_compl
  have he (w : ℂ) (hw : D.S w ≠ 0) :
      HasDerivAt (D.ζ - FW.zeta P) 0 w := by
    have ha := hd P w (fun j h => hw (h.symm ▸ hz j))
    simpa only [hX,sub_self] using (D.hζ w hw).sub ha
  obtain ⟨a,ha⟩ := ho.exists_is_const_of_deriv_eq_zero
    (count.isConnected_compl_of_one_lt_rank (by simp)).2
    (f := D.ζ - FW.zeta P)
    (fun w hw => (he w hw).differentiableAt.differentiableWithinAt)
    (fun {w} hw => (he w hw).deriv)
  have lim := residue_logDeriv D.hd _ (hz k) (sigma.simple _ (hz k))
    (fun w => FW.zeta P w + a) (by
      intro w hw
      rw [D.hlog w hw]
      have hw' : D.ζ w - FW.zeta P w = a := ha w hw
      linear_combination hw')
  have aux : Tendsto (fun t => (t - FW.period P k) * a)
      (𝓝[≠] (FW.period P k)) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℂ => (t - FW.period P k) * a) (FW.period P k) := by
      fun_prop
    simpa only [sub_self,zero_mul] using
      (hc.continuousWithinAt (s := {FW.period P k}ᶜ)).tendsto
  simpa only [Pi.sub_apply,mul_add,add_sub_cancel_right,sub_zero] using lim.sub aux

theorem manyPairAddition {I : Type}
    (E : I → EllipticChart (fun _ : I => Empty))
    (periods : I → FW.Periods) (Λ η : I → ℤ × ℤ →+ ℂ)
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (hX : ∀ i, (E i).X = FW.wp (periods i))
    (dlmf : DlmfZetaPrime) (compact : ∀ i, FW.RainerCompact (periods i)) :
    (∀ i, FW.OneVariable (periods i) {0}) ∧
    (∀ i, FW.Addition (periods i) (E i) i {0}) := by
  constructor
  · intro i
    have hd := classicalZetaDerivative_of_dlmf dlmf
    have poles : FW.ZetaPoles (periods i) :=
      ⟨FW.markedZetaRegular _ hd, FW.markedZetaQuasi _ hd,
        pairZetaPrincipal (E i) (periods i) (Λ i) (η i) (sigma i) (period_eq i) (zeros i) (hX i) hd⟩
    have residue := FW.torusResidues_of_rainerTotal (FW.rainerTotal_of_compact (compact i))
    exact FW.oneVariable_of_laurent
      (FW.laurentExpansion_of_contour (FW.contourLaw_of_residues residue poles)
        (FW.laurentCircle_classical hd (periods i) {0}))
      (FW.markedLaurentCauchy _ _)
  · intro i
    refine ⟨congrFun (hX i), ?_, fun j => Empty.elim j, ?_, ?_⟩
    · exact fun _ hu hn => (hn (Finset.mem_singleton.mp hu)).elim
    · exact fun _ _ _ _ hu hn => (hn (Finset.mem_singleton.mp hu)).elim
    · exact fun _ _ _ _ hu hn => (hn (Finset.mem_singleton.mp hu)).elim

#print axioms manyPairAddition
end Q484.JointCrystal

