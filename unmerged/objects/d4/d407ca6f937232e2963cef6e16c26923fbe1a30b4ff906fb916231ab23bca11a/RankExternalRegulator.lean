import Q484.HeightFull.RankStandardSource
import Q484.HeightFull.RankStandardParam
import Q484.HeightFull.Rank63RegulatorActual
namespace Q484.Height
open Q484.HeightFull PowerSeries Filter Topology Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical
local instance rankExternalRegulatorPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Nonempty I]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem rank_external_regulator (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (basis : Module.Basis I ℤ
      ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (hp : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (P i) = basis i) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    ∃ e : ℚ_[p.val] → bernardiFibre W p, Filter.map e (𝓝 0) = 𝓝 0 ∧
    (∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2) ∧
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      norm h ∧ (∀ h', norm h' → h' = h) ∧
      (∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
        (∀ᶠ u in 𝓝 0, L (e u) = u) ∧ q = L.comp (bernardiActualPoint W p.val)) ∧
      ((∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
        let s := fun i => ((-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
          (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) : ℚ) : ℚ_[p.val])
        let chi := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
          ((m : ℚ_[p.val]) * q (P i))
        let x := bernardiGridFrame l (bernardiSum (R₀ + C ((W.b₂ : ℚ_[p.val])/12))) bernardiX q P m chi s
        rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2) x) →
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        RankRegulatorStatement F T P q h) := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  have topology : ∀ q, top q = rankProjectiveTopology W q := fun _ => rfl
  letI grp : ∀ q, IsTopologicalAddGroup (bernardiFibre W q) :=
    fun q => rankStandardTopologyGroup W q rfl (addition W q hW)
  letI compact : ∀ q, CompactSpace (bernardiFibre W q) :=
    fun q => rankStandardTopologyCompact W q hW
  letI sep : ∀ q, TotallySeparatedSpace (bernardiFibre W q) :=
    fun q => rankStandardTopology W q rfl
  obtain ⟨x,y,z,cx,cy,cz,hx0,hy0,hz0,hlift⟩ := rankAnalyticLift W topology p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx0 hy0 hz0 hlift
  obtain ⟨u,w,param⟩ := rankStandardParam W p hW topology
  obtain ⟨log,root,primitive⟩ := rankLongPrimitive W p hW localLog origin u w param
  exact rank63_standard_period_regulator W p hW topology u w log root param primitive lattice sigma P basis hp

#print axioms rank_external_regulator
end Q484.Height
