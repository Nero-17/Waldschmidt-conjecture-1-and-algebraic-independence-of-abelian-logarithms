import Q484.HeightFull.Rank63JointCofinal
import Q484.HeightFull.MarkedOrbitLocalS
import Q484.HeightFull.MarkedOrbitLocalInput

namespace Q484.Height
open Q484.Signed Q484.Crystal Q484.HeightGrid Q484.HeightFull PowerSeries
set_option maxHeartbeats 1600000

theorem rankStopWaveFinishTorFrame {I : Type} [LinearOrder I] [Fintype I]
    (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    (R₀ : PowerSeries ℚ_[p]) (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (m : ℕ) (D : PairIndex I → ℚˣ)
    (hD : ∀ j, (D j : ℚ) = orbitDRatio (fun i => m • P i)
      (fun x => (Nat.sqrt (bernardiX x).den : ℚ)) j) :
    let pts := fun i => m • P i
    let par := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
    let σ := bernardiSum (R₀ + C ((W.b₂ : ℚ_[p])/12))
    let chi := fun x => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])) R₀ (q x)
    let t := fun x => chi x - 1 / (par x : ℚ_[p])
    let x := rank63Frame W p R₀ l q P m
    (∀ i, x (.inl (.inl (i,0))) = q (pts i)) ∧
    (∀ i, x (.inl (.inl (i,1))) = t (pts i)) ∧
    (∀ i, x (.inr i) = chi (pts i)) ∧
    (∀ j, x (.inl (.inr j)) =
      bernardiUpperLog l (((D j : ℚ) : ℚ_[p]) / orbitΘ pts q σ j) + orbitTq pts q t j) := by
  intro pts par σ chi t x
  have hs (i : I) : par (pts i) = -2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
      (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) := by
    unfold par markedOrbitS
    rw [WeierstrassCurve.map_b₂]
    rfl
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun j => ?_⟩
  · rw [show q (pts i) = (m : ℚ_[p]) * q (P i) by simp [pts]]
    rfl
  · unfold t chi
    rw [hs,show q (pts i) = (m : ℚ_[p]) * q (P i) by simp [pts]]
    rfl
  · unfold chi
    rw [show q (pts i) = (m : ℚ_[p]) * q (P i) by simp [pts]]
    rfl
  · simp only [x,rank63Frame,bernardiGridFrame,cmReceivingFrame,Sum.elim_inl,
      Sum.elim_inr,cmCentralValue,zero_mul,add_zero,orbitTq,t,chi,hs,orbitΘ,hD,
      orbitDRatio,σ]
    rw [smul_add m (P j.val.1) (P j.val.2)]
    simp only [pts,map_nsmul,nsmul_eq_mul,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
    congr 2
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

#print axioms rankStopWaveFinishTorFrame
end Q484.Height

