import Q484.HeightFull.MarkedOrbitHeightPolar
import Q484.HeightFull.RankStop63MarkedJointAt
import Q484.HeightFull.MarkedOrbitLocalComplete
namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid
open Q484.HeightFull Q484.HeightDisk
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
local instance rankActualDeepPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
theorem rankStopActualDeep {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [top : ∀ w, TopologicalSpace (bernardiFibre W w)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (topology : ∀ w, top w = rankProjectiveTopology W w)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A))
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hl : NormalizedLog p.val (RingHom.id ℚ_[p.val]) l)
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (run : ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p.val (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) l q P m)) :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      let A := fun i => m • P i
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let χ := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q (A i))
      let s := fun i => (markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ)) (A i) : ℚ_[p.val])
      ∀ t : I → ℚ_[p.val], (∀ i, t i = χ i - 1 / s i) →
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (algebraMap ℚ_[p.val] T ∘ Sum.elim
          (Sum.elim (fun i => q (A i)) t)
          (fun z : PairIndex I => heightPolar h (A z.val.1) (A z.val.2))) := by
  intro k hk
  obtain ⟨m,hm,dv,ind⟩ := rankStop63MarkedJointAt W p topology d q eq l hl h hh P free run k hk
  refine ⟨m,hm,dv,?_⟩
  intro A R₀ χ s t ht T F _ _ _ _ _ _ _ _
  have he (i j : I) : heightPolar h (A i) (A j) =
      (m : ℚ_[p.val])^2 * heightPolar h (P i) (P j) := by
    unfold A heightPolar
    rw [← smul_add m (P i) (P j),bernardi_quad_nsmul h hh.1,bernardi_quad_nsmul h hh.1,bernardi_quad_nsmul h hh.1]
    ring
  have hs (i : I) : s i = ((-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
      (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) : ℚ) : ℚ_[p.val]) := by
    unfold s markedOrbitS
    rw [WeierstrassCurve.map_b₂]
    rfl
  rw [funext ht]
  simp only [he,χ,hs]
  simp only [A,map_nsmul,nsmul_eq_mul]
  simpa only [map_nsmul,nsmul_eq_mul] using! ind (T:=T) (F:=F)
#print axioms rankStopActualDeep
theorem rankStopActualDeepOfMatched {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [top : ∀ w, TopologicalSpace (bernardiFibre W w)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (topology : ∀ w, top w = rankProjectiveTopology W w)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A))
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hl : NormalizedLog p.val (RingHom.id ℚ_[p.val]) l)
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (matched : ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
      let A := fun i => m • P i
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let s := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let t := fun x => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q x) -
        1 / (s x : ℚ_[p.val])
      let σ := bernardiSum (R₀ + C ((W.b₂ : ℚ_[p.val])/12))
      let den := fun x : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX x).den : ℚ)
      ∃ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS A s j) ∧
      (∀ j, (D j : ℚ) = orbitDRatio A den j) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) ≠ 0) ∧
      (∀ j, orbitΘ A q σ j ≠ 0) ∧
      (∀ j, ‖orbitTq A q t j‖ ≤ twistRadius p.val) ∧
      (∀ j, ‖((D j : ℚ) : ℚ_[p.val]) / orbitΘ A q σ j‖ = 1))
    (run : ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p.val (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) l q P m)) :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      let A := fun i => m • P i
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let s := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let t := fun x => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q x) -
        1 / (s x : ℚ_[p.val])
      let σ := bernardiSum (R₀ + C ((W.b₂ : ℚ_[p.val])/12))
      let den := fun x : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX x).den : ℚ)
      ∃ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS A s j) ∧
      (∀ j, (D j : ℚ) = orbitDRatio A den j) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) ≠ 0) ∧
      (∀ j, orbitΘ A q σ j ≠ 0) ∧
      (∀ j, ‖orbitTq A q t j‖ ≤ twistRadius p.val) ∧
      (∀ j, ‖((D j : ℚ) : ℚ_[p.val]) / orbitΘ A q σ j‖ = 1) ∧
      (∀ j, heightPolar h (A j.val.1) (A j.val.2) =
        bernardiLogValue l (((D j : ℚ) : ℚ_[p.val]) / orbitΘ A q σ j) -
        ((W.b₂ : ℚ_[p.val])/12) * q (A j.val.1) * q (A j.val.2)) ∧
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (algebraMap ℚ_[p.val] T ∘ Sum.elim
          (Sum.elim (fun i => q (A i)) (fun i => t (A i)))
          (fun z : PairIndex I => heightPolar h (A z.val.1) (A z.val.2))) := by
  obtain ⟨a,ha,loc⟩ := matched
  obtain ⟨b,hb,pol⟩ := markedOrbitHeightPolar W p topology d q eq l hl h hh P free
  intro k hk
  obtain ⟨m,hm,dv,ind⟩ := rankStopActualDeep W p topology d q eq l hl h hh P free run
    (k * (a*b)) (Nat.mul_pos hk (Nat.mul_pos ha hb))
  have ab := dvd_trans (dvd_mul_left (a*b) k) dv
  obtain ⟨S,D,hS,hD,hs,hΘ,small,unit⟩ := loc m hm (dvd_trans (dvd_mul_right a b) ab)
  refine ⟨m,hm,dvd_trans (dvd_mul_right k (a*b)) dv,?_⟩
  intro A R₀ s t σ den
  refine ⟨S,D,hS,hD,hs,hΘ,small,unit,?_,?_⟩
  · intro j
    have he (i j : I) : heightPolar h (A i) (A j) =
        (m : ℚ_[p.val])^2 * heightPolar h (P i) (P j) := by
      unfold A heightPolar
      rw [← smul_add m (P i) (P j),bernardi_quad_nsmul h hh.1,bernardi_quad_nsmul h hh.1,bernardi_quad_nsmul h hh.1]
      ring
    rw [he,hD j]
    simpa only [orbitDRatio,orbitΘ,den,A,R₀,σ,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,map_add]
      using! pol m hm (dvd_trans (dvd_mul_left b a) ab) j
  · intro T F _ _ _ _ _ _ _ _
    exact ind (fun i => t (A i)) (fun _ => rfl) (T:=T) (F:=F)
#print axioms rankStopActualDeepOfMatched
end Q484.Height
