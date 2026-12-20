import Q484.HeightFull.RankStopWaveFinishTorSmall
import Q484.HeightFull.RankStopWaveFinishGeometry
namespace Q484.Height
open Q484.HeightGrid Q484.Crystal Q484.Signed Filter
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable {p : ℕ} [Fact p.Prime]

def rank63ExactBatch (row col : J → I) (x : MarkParam I J → ℚ_[p]) : Prop :=
  ∃ (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ),
    Ω.det = twistTau ∧
    ChosenBatches row col 1 1 Ω.adjugate (fun i => (twistV Ω B i 0, twistV Ω B i 1)) (-γ) p x
end Q484.Height
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct
set_option maxHeartbeats 4000000 in
theorem rank63ExactBatch.ofStopPickedGeometryAt (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    (hdet : Ω.det = twistTau) (hΩ : Ω.adjugate.det ≠ 0)
    (geometry : ∀ [Nonempty (MarkParam I J)],
      ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
      ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ r : ℕ, 0 < r → ∀ c : (Fin (2*r) → Col I J) → ℚ,
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r Ω.adjugate y) = Ω.adjugate.det ^ r * aeval y f) →
      ∃ (ε : ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ),
      let d := Fintype.card (MarkWord I J (2*r))
      let w := twistStoppedVector row col ε Ω B γ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
        (∀ᶠ l in atTop, ∀ i < j l,
          cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
          stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
        (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) ∧
        let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) ∧
          (∀ t, NeZero (seq t ^ (2*r))) ∧ (∀ t, q t ∣ seq t ^ (2*r)) ∧
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) ∧
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
              (forms t) (pool t) p (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) ∧
          RankStopStable row col ε r w (cutoff b₀) j (level b₀ d) ∧
          ChosenOrbitSequenceAt row col r f a p x seq) :
    rank63ExactBatch row col x := by
  refine ⟨Ω,0,0,hdet,?_⟩
  by_cases h : Nonempty (MarkParam I J)
  · letI := h
    have levels : HasMarkedGrids Ω.adjugate (projectMarks x) := by
      let U := Ω.adjugate
      intro f hf hz a ha r c read
      have hr : 0 < r := by
        by_contra! h
        obtain rfl := Nat.eq_zero_of_le_zero h
        let k : ℚ := aeval (fun i => (a i : ℚ)) f
        have const : f = C k := by
          by_contra ne
          obtain ⟨u,hu⟩ := integralAnchor (K := ℂ) (f - C k) (sub_ne_zero.mpr ne)
          have he : markedSample 0 U (fun i => (a i : ℂ)) = markedSample 0 U (fun i => (u i : ℂ)) := by
            funext i
            simp [markedSample,pureCoordinates]
          have heq := (read (fun i => (a i : ℂ))).symm.trans
            ((congrArg (continuousRationalFunctional ℂ c) he).trans (read (fun i => (u i : ℂ))))
          simp only [pow_zero,one_mul] at heq
          have hk : algebraMap ℚ ℂ k = aeval (fun i => (a i : ℂ)) f := by
            change ((Algebra.ofId ℚ ℂ).comp (aeval (fun i => (a i : ℚ)))) f = _
            congr 1
            ext i
            simp
          apply hu
          rw [map_sub,aeval_C,hk,heq,sub_self]
        rw [const,aeval_C] at hz
        have hzero : k = 0 := (algebraMap ℚ ℚ_[p]).injective (hz.trans (map_zero _).symm)
        exact hf (const.trans (by rw [hzero,map_zero]))
      let Φ := continuousRationalFunctional ℂ c
      let dim := Fintype.card (MarkWord I J (2*r))
    
      obtain ⟨ε,B,γ,b₀,hb,j,growth,prev,stop,seq,q,scale,nz,hq,hd,sample,stable,orbit⟩ := geometry f hf hz a ha r hr c read
      let w := twistStoppedVector row col ε Ω B γ 0
      let v := fun i => (twistV Ω B i 0, twistV Ω B i 1)
      apply rankStopReadResidual row col ε Ω.adjugate (projectMarks x) hΩ f hf hz a ha r c read v (-γ + 0)
      cases orbit with
      | @mk Δ scale k d₀ hk hd hpositive initial hinitial eF eD BF cW cM α b hα he hb cA E hbA hcE hwE
          Base _ _ place _ _ _ α₁ hα₁ L _ _ _ data =>
        have bounds : ∀ᶠ l in atTop, stageSize dim (level b₀ dim l) (j l) ≤ seq l ∧
            seq l ≤ 2*stageSize dim (level b₀ dim l) (j l) := by
          filter_upwards [sample] with l hs
          rw [hs.1]
          exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
        have recv := rankStopScaledResidualAt row col r f a scale hk hd hpositive initial hinitial eF eD BF cW cM
          hα he hb cA E hbA hcE hwE p place hα₁ (L:=L) x Ω ε B γ hΩ ha Φ read b₀ j data growth prev stable bounds
        unfold RankStopStable at stable

        refine ⟨(1+eD+1)+1,residual_of_gridTensor row col r Ω.adjugate f a ε 1 v (-γ + 0)
          Φ ha (1+eD+1) (cutoff b₀) (fun l => stageError dim (level b₀ dim l))
          j _ growth prev stable ?_⟩
        filter_upwards [recv,bounds,growth.eventually (eventually_ge_atTop 2)] with l hl hs hg
        obtain ⟨t,b',ht,hb',trace⟩ := hl
        refine ⟨seq l,hs.1,hs.2,t*b'+1,?_,trace hz⟩
        rw [pow_succ]
        have htwo := hg.trans hs.1
        have hp : 0 < seq l ^ (1+eD) := pow_pos (by omega) _
        have := Nat.mul_le_mul_left (seq l ^ (1+eD)) htwo
        have bound := Nat.mul_le_mul ht hb'
        rw [← pow_add] at bound
        omega
    
    have hi := marked_independent_of_grids ℚ Ω.adjugate (projectMarks x) levels
    intro f hf hz
    exact (hf (algebraicIndependent_iff.mp hi f hz)).elim
  · exact chosenEmpty h

#print axioms rank63ExactBatch.ofStopPickedGeometryAt
end Q484.Height



open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankWaveExactMultiplesPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
open Q484.Local Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical Q484.Mixed
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

open Q484.HeightDisk
theorem rankStopWaveExactMultiples [Nonempty I]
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
      rank63ExactBatch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p.val R₀ l q P m) := by
  intro geometry R₀
  let f := rankFrameImage W hW L
  unfold RankStopWaveFinishGeometry at geometry
  dsimp only at geometry
  obtain ⟨N,hN,deliver⟩ := geometry
  obtain ⟨Z,hZ,zsmall⟩ := rankStopWaveFinishSmall W topology hW addition p
  obtain ⟨U',hu,V',hv,hchi⟩ := rankChiNeighborhood W p topology d q eq
  have hΩ := data.chartOmega legendre (classicalZetaDerivative_of_dlmf dlmf)
    hζ (fun z _ => congrFun hX z) horient
  obtain ⟨n,hn,loc⟩ := markedOrbitLocalMatched W p hW topology d q eq P free
  obtain ⟨b,hb,tiny⟩ := rankStopWaveFinishTorSmall W p hW topology d q eq l hl h hh P free
  obtain ⟨k,hk,dv,all⟩ := rank63FrameChoice W p q P free globalLog (inter_mem hU hu)
    (inter_mem hV hv) f (rankFrameImage_injective W hW L) (b*(n*(N*Z))) (Nat.mul_pos hb (Nat.mul_pos hn (Nat.mul_pos hN hZ)))
  refine ⟨k,by omega,?_⟩
  intro m hm₀ hkm
  have hm := hk.trans (Nat.le_of_dvd hm₀ hkm)
  have hdb := dvd_trans dv hkm
  have hd := dvd_trans (dvd_mul_left (n*(N*Z)) b) hdb
  have hNZ := dvd_trans (dvd_mul_left (N*Z) n) hd
  obtain ⟨zs,zn⟩ := zsmall m (dvd_trans (dvd_mul_left Z N) hNZ) P (fun i => cm_point_free free i m hm₀)
  obtain ⟨S,D,hS,hD,hs,hΘ,hsmall,hunit,hcast⟩ :=
    loc m (by omega) (dvd_trans (dvd_mul_right n (N*Z)) hd)
  obtain ⟨small,ind,coords⟩ := all m hm₀ hkm
  refine rank63ExactBatch.ofStopPickedGeometryAt _ _ (twistPeriods data.Λ data.quasi)
    p.val _ hΩ ?_ ?_
  · rw [twist_det _ hΩ,twistTau]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  · intro inst poly hpoly hz a ha r hr coeff Φ read
    have run := deliver m hm (dvd_trans (dvd_mul_right N Z) hNZ) zs zn (fun a ha => ⟨(small a ha).1.1,(small a ha).2.1⟩)
      (fun a ha hn => hchi _ hn (small a ha).1.2 (small a ha).2.2) ind coords
      S D hS hD hs hΘ hsmall hunit hcast (tiny m hm₀ (dvd_trans (dvd_mul_right b (n*(N*Z))) hdb))
    obtain ⟨ε,z,t,gamma₀,rest⟩ := run poly hpoly hz a ha r hr coeff read
    exact ⟨ε,twistLiftColumns z t,gamma₀,rest⟩
#print axioms rankStopWaveExactMultiples

end Q484.Height
