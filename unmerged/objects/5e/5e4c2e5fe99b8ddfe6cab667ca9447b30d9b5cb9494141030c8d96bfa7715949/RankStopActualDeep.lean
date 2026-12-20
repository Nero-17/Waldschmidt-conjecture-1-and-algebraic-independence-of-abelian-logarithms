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
end Q484.Height
