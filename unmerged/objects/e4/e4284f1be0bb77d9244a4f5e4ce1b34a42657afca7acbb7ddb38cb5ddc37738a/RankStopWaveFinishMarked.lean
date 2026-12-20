import Q484.HeightFull.RankStopWaveFinishMultiples
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankWaveFinishMarkedPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
open Q484.Local Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical Q484.Mixed
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

open Q484.HeightDisk
theorem rankStopWaveFinishMarked [Nonempty I]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) (addition : rankAdditionSource) [top : ∀ w, TopologicalSpace (bernardiFibre W w)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (globalLog : ∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
      q = L.comp (bernardiActualPoint W p.val))
    {U : Set (bernardiFibre W p)} {V : Set ℚ_[p.val]}
    (hU : U ∈ 𝓝 0) (hV : V ∈ 𝓝 0)
    (topology : ∀ w, top w = rankProjectiveTopology W w)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A))
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hl : NormalizedLog p.val (RingHom.id ℚ_[p.val]) l)
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h)
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {plane : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion plane]
    {s : ∀ i, standardObject A plane i ⟶ E.total} {c : L}
    (data : MarkedArchClassical E plane s c (algebraMap ℚ L ((W.c₄ : ℚ)/12)))
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hX : data.X = FW.wp data.periods)
    (horient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime) :
    RankStopWaveFinishGeometry W p hW q P U V R l data →
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
      let s := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let t := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
        (q (m • P i)) - 1 / (s (m • P i) : ℚ_[p.val])
      let σ := bernardiSum (R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12))
      let g := bernardiGridMark (bernardiUpperLog l) bernardiX (σ ∘ q) q P m t
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (algebraMap ℚ_[p.val] T ∘ Sum.elim
          (Sum.elim (fun i => q (m • P i)) t) g) := by
  intro geometry R₀
  obtain ⟨k,hk,run⟩ := rankStopWaveFinishMultiples W p hW addition q P free globalLog hU hV
    topology d eq l hl h hh data hζ hX horient legendre dlmf geometry
  refine ⟨k,hk,?_⟩
  intro m hm hd s t σ g T F _ _ _ _ _ _ _ _
  have marks := (run m hm hd).independent
  simp only [rank63Frame] at marks
  rw [(project_bernardiGridFrame _ _ _ _ _ _ _ _).1] at marks
  let f : (I ⊕ I) ⊕ PairIndex I → MarkIndex I (PairIndex I) :=
    Sum.elim (Sum.elim (fun i => Sum.inl (i,0)) (fun i => Sum.inl (i,1))) Sum.inr
  have hf : Function.Injective f := by
    rintro ((i | i) | i) ((j | j) | j) <;> simp [f]
  have hi : AlgebraicIndependent ℚ (Sum.elim (Sum.elim (fun i => q (m • P i)) t) g) := by
    convert marks.comp f hf using 1
    funext z
    rcases z with (i | i) | i <;> simp [f,g,σ,t,s,markedOrbitS,map_nsmul,nsmul_eq_mul,R₀]
  let emb : ℚ_[p.val] →ₐ[ℚ] T :=
    { algebraMap ℚ_[p.val] T with commutes' := fun r => by simp }
  exact (hi.map' (f := emb) emb.injective).extendScalars F
#print axioms rankStopWaveFinishMarked
end Q484.Height

