import Q484.HeightFull.RankArchGeneratedLog
import Q484.HeightFull.Rank63JointCofinal
import Q484.HeightFull.MarkedOrbitLocalS
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Signed Q484.Mixed NormedSpace PowerSeries
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem rankArchGeneratedLogRatio {I G : Type} [LinearOrder I] [AddCommGroup G]
    {p : ℕ} [Fact p.Prime] (g : ℚ_[p] → ℚ_[p])
    (x : G → ℚ) (S : ℚ_[p] → ℚ_[p]) (q : G →+ ℚ_[p]) (P : I → G)
    (m : ℕ) (t : G → ℚ_[p]) (j : PairIndex I) :
    let B := fun i => m • P i
    let d := fun a => (Nat.sqrt (x a).den : ℚ)
    bernardiGridMark g x (S ∘ q) q P m (fun i => t (B i)) j =
      g ((orbitDRatio B d j : ℚ_[p]) / orbitΘ B q S j) + orbitTq B q t j := by
  intro B d
  simp only [bernardiGridMark,Function.comp_apply,B,d,orbitDRatio,orbitΘ,orbitTq,
    Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,smul_add,map_add]
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem rankArchGeneratedFrame {I : Type} [LinearOrder I] [Fintype I]
    (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    (R₀ : PowerSeries ℚ_[p]) (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (hl : NormalizedLog p (RingHom.id ℚ_[p]) l)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (m : ℕ)
    (logp : ℚ_[p] → ℚ_[p]) (hlog : logp p = 0)
    (hmul : ∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → logp (x*y) = logp x + logp y)
    (he : ∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → logp (exp y) = y)
    (D : PairIndex I → ℚˣ) :
    let B := fun i => m • P i
    let d := fun a : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX a).den : ℚ)
    let S := bernardiSum (R₀ + C ((W.b₂ : ℚ_[p])/12))
    let t := fun a => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])) R₀ (q a) -
      1 / (markedOrbitS (W.map (Int.castRingHom ℚ)) a : ℚ_[p])
    let x := rank63Frame W p R₀ l q P m
    (∀ j, (D j : ℚ) = orbitDRatio B d j) →
    (∀ j, orbitΘ B q S j ≠ 0) →
    (∀ i, x (.inl (.inl (i,0))) = q (B i)) ∧
    (∀ i, x (.inl (.inl (i,1))) = t (B i)) ∧
    ∀ j, x (.inl (.inr j)) =
      logp (((D j : ℚ) : ℚ_[p]) / orbitΘ B q S j) + orbitTq B q t j := by
  intro B d S t x hD hΘ
  let s := fun i => (markedOrbitS (W.map (Int.castRingHom ℚ)) (B i) : ℚ_[p])
  let chi := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])) R₀ (q (B i))
  have eq : x = bernardiGridFrame l S bernardiX q P m chi s := by
    have es (i : I) : s i = ((-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
        (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) : ℚ) : ℚ_[p]) := by
      unfold s
      rw [markedOrbitS,WeierstrassCurve.map_b₂]
      rfl
    rw [funext es]
    simp only [x,rank63Frame,chi,B,S,map_nsmul,nsmul_eq_mul]
  have proj := (project_bernardiGridFrame l S bernardiX q P m chi s).1
  rw [← eq] at proj
  refine ⟨fun i => ?_,fun i => ?_,fun j => ?_⟩
  · have h := congrFun proj (.inl (i,0))
    simpa only [projectMarks,Sum.elim_inl,if_true,B,map_nsmul,nsmul_eq_mul] using h
  · exact congrFun proj (.inl (i,1))
  · have h : x (.inl (.inr j)) = bernardiGridMark (bernardiUpperLog l) bernardiX
        (S ∘ q) q P m (fun i => t (B i)) j := congrFun proj (.inr j)
    rw [h,rankArchGeneratedLogRatio]
    have hn : ((D j : ℚ) : ℚ_[p]) / orbitΘ B q S j ≠ 0 :=
      div_ne_zero (Rat.cast_ne_zero.mpr (D j).ne_zero) (hΘ j)
    rw [← rankArchGeneratedLog p l hl logp hlog hmul he _ hn,hD]
#print axioms rankArchGeneratedFrame
end Q484.HeightFull
