import Q484.HeightFull.RankStopPickedReadAt
import Q484.HeightFull.RankStopActualDeep
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankActualWaveReadPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
open Q484.Local Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical Q484.Mixed
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

open Q484.HeightDisk
def RankStopWaveResult (Ω : Matrix (Fin 2) (Fin 2) ℂ) (prime : ℕ) [Fact prime.Prime]
    (order : ℕ) (poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ)
    (choice : MarkIndex I (PairIndex I) → ℤ) (x : MarkParam I (PairIndex I) → ℚ_[prime]) : Prop :=
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
      ∃ (ε : ℂ) (z t : I → ℂ) (gamma₀ : PairIndex I → ℂ),
      let B := twistLiftColumns z t
      let d := Fintype.card (MarkWord I (PairIndex I) (2*order))
      let w := twistStoppedVector row col ε Ω B gamma₀ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
        (∀ᶠ l in atTop, ∀ i < j l,
          cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
          stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
        (∀ᶠ t in atTop, markStopped order d w (cutoff b₀ t) (level b₀ d t) (j t)) ∧
        let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*order)) (pureCoordinates (2*order) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) ∧
          (∀ t, NeZero (seq t ^ (2*order))) ∧ (∀ t, q t ∣ seq t ^ (2*order)) ∧
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*order)) ∧
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*order) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*order) w)
              (forms t) (pool t) prime (2*order) (stageSize d (level b₀ d t) (j t)) (q t)) ∧
          RankStopStable row col ε order w (cutoff b₀) j (level b₀ d) ∧
          ChosenOrbitSequenceAt row col order poly choice prime x seq

theorem rankStopActualWaveReadAt [Nonempty I]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) [top : ∀ w, TopologicalSpace (bernardiFibre W w)] [IsTopologicalAddGroup (bernardiFibre W p)]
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
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {plane : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion plane]
    {s : ∀ i, standardObject A plane i ⟶ E.total} {c : L}
    (data : MarkedArchClassical E plane s c (algebraMap ℚ L ((W.c₄ : ℚ)/12)))
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hX : data.X = FW.wp data.periods)
    (horient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime) :
    let f := rankFrameImage W hW L
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12)
    (∀ m : ℕ, 2 ≤ m →
      (∀ a ∈ AddSubgroup.closure (Set.range P),
        bernardiActualPoint W p.val (m • a) ∈ U ∧ q (m • a) ∈ V) →
      (∀ a ∈ AddSubgroup.closure (Set.range P), m • a ≠ 0 →
        q (m • a) ≠ 0 ∧ bernardiSum short (q (m • a)) ≠ 0 ∧
        cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q (m • a)) =
          (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.derivative (bernardiSeries short)) *
            (q (m • a))^n) / bernardiSum short (q (m • a))) →
      LinearIndependent ℤ (fun i => f (m • P i)) →
      (∀ i, markedX (f (m • P i)) ≠ 0 ∧ markedY (f (m • P i)) ≠ 0) →
      let pts := fun i => m • P i
      let par := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let den := fun x : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX x).den : ℚ)
      let σ := bernardiSum short
      let t := fun x => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q x) -
        1 / (par x : ℚ_[p.val])
      ∀ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS pts par j) →
      (∀ j, (D j : ℚ) = orbitDRatio pts den j) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) ≠ 0) →
      (∀ j, orbitΘ pts q σ j ≠ 0) →
      (∀ j, ‖orbitTq pts q t j‖ ≤ twistRadius p.val) →
      (∀ j, ‖((D j : ℚ) : ℚ_[p.val]) / orbitΘ pts q σ j‖ = 1) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) * ((D j : ℚ) : ℚ_[p.val]) =
        ((orbitSmallS pts par j * orbitDRatio pts den j : ℚ) : ℚ_[p.val])) →
      let Ω := twistPeriods data.Λ data.quasi
      let x := rank63Frame W p.val R₀ l q P m
      ∀ [Nonempty (MarkParam I (PairIndex I))],
      ∀ f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
      ∀ a : MarkIndex I (PairIndex I) → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ r : ℕ, 0 < r → ∀ c : (Fin (2*r) → Col I (PairIndex I)) → ℚ,
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r Ω.adjugate y) = Ω.adjugate.det ^ r * aeval y f) →
      RankStopWaveResult Ω p.val r f a x) →
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p.val R₀ l q P m) := by
  intro f R₀ short geometry
  obtain ⟨U',hu,V',hv,hchi⟩ := rankChiNeighborhood W p topology d q eq
  have hΩ := data.chartOmega legendre (classicalZetaDerivative_of_dlmf dlmf)
    hζ (fun z _ => congrFun hX z) horient
  intro k hk
  obtain ⟨n,hn,loc⟩ := markedOrbitLocalMatched W p hW topology d q eq P free
  obtain ⟨m,hm,dv,all⟩ := rank63FrameChoice W p q P free globalLog (inter_mem hU hu)
    (inter_mem hV hv) f (rankFrameImage_injective W hW L) (k*n) (Nat.mul_pos hk hn)
  obtain ⟨S,D,hS,hD,hs,hΘ,hsmall,hunit,hcast⟩ :=
    loc m (by omega) (dvd_trans (dvd_mul_left n k) dv)
  obtain ⟨small,ind,coords⟩ := all m (by omega) dvd_rfl
  refine ⟨m,by omega,dvd_trans (dvd_mul_right k n) dv,rank63Batch.ofStopPickedGeometryAt _ _ (twistPeriods data.Λ data.quasi)
    p.val _ ?_ ?_⟩
  · rw [twist_det _ hΩ,twistTau]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  · intro inst poly hpoly hz a ha r hr coeff Φ read
    have run := geometry m hm (fun a ha => ⟨(small a ha).1.1,(small a ha).2.1⟩)
      (fun a ha hn => hchi _ hn (small a ha).1.2 (small a ha).2.2) ind coords
      S D hS hD hs hΘ hsmall hunit hcast
    obtain ⟨ε,z,t,gamma₀,rest⟩ := run poly hpoly hz a ha r hr coeff read
    exact ⟨ε,twistLiftColumns z t,gamma₀,rest⟩
#print axioms rankStopActualWaveReadAt

def RankStopWaveGeometry
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (U : Set (bernardiFibre W p)) (V : Set ℚ_[p.val]) (R : PowerSeries ℚ)
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {plane : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion plane]
    {s : ∀ i, standardObject A plane i ⟶ E.total} {c : L}
    (data : MarkedArchClassical E plane s c (algebraMap ℚ L ((W.c₄ : ℚ)/12))) : Prop :=
    let f := rankFrameImage W hW L
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12)
    (∀ m : ℕ, 2 ≤ m →
      (∀ a ∈ AddSubgroup.closure (Set.range P),
        bernardiActualPoint W p.val (m • a) ∈ U ∧ q (m • a) ∈ V) →
      (∀ a ∈ AddSubgroup.closure (Set.range P), m • a ≠ 0 →
        q (m • a) ≠ 0 ∧ bernardiSum short (q (m • a)) ≠ 0 ∧
        cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q (m • a)) =
          (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.derivative (bernardiSeries short)) *
            (q (m • a))^n) / bernardiSum short (q (m • a))) →
      LinearIndependent ℤ (fun i => f (m • P i)) →
      (∀ i, markedX (f (m • P i)) ≠ 0 ∧ markedY (f (m • P i)) ≠ 0) →
      let pts := fun i => m • P i
      let par := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let den := fun x : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX x).den : ℚ)
      let σ := bernardiSum short
      let t := fun x => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q x) -
        1 / (par x : ℚ_[p.val])
      ∀ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS pts par j) →
      (∀ j, (D j : ℚ) = orbitDRatio pts den j) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) ≠ 0) →
      (∀ j, orbitΘ pts q σ j ≠ 0) →
      (∀ j, ‖orbitTq pts q t j‖ ≤ twistRadius p.val) →
      (∀ j, ‖((D j : ℚ) : ℚ_[p.val]) / orbitΘ pts q σ j‖ = 1) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) * ((D j : ℚ) : ℚ_[p.val]) =
        ((orbitSmallS pts par j * orbitDRatio pts den j : ℚ) : ℚ_[p.val])) →
      let Ω := twistPeriods data.Λ data.quasi
      let x := rank63Frame W p.val R₀ l q P m
      ∀ [Nonempty (MarkParam I (PairIndex I))],
      ∀ f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
      ∀ a : MarkIndex I (PairIndex I) → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ r : ℕ, 0 < r → ∀ c : (Fin (2*r) → Col I (PairIndex I)) → ℚ,
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r Ω.adjugate y) = Ω.adjugate.det ^ r * aeval y f) →
      RankStopWaveResult Ω p.val r f a x)

theorem rankStopActualWaveDeepAt [Nonempty I]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) [top : ∀ w, TopologicalSpace (bernardiFibre W w)] [IsTopologicalAddGroup (bernardiFibre W p)]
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
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {plane : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion plane]
    {s : ∀ i, standardObject A plane i ⟶ E.total} {c : L}
    (data : MarkedArchClassical E plane s c (algebraMap ℚ L ((W.c₄ : ℚ)/12)))
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hX : data.X = FW.wp data.periods)
    (horient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime)
    (hl : NormalizedLog p.val (RingHom.id ℚ_[p.val]) l)
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h)
    (geom : RankStopWaveGeometry W p hW q P U V R l data) :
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
          (fun z : PairIndex I => heightPolar h (A z.val.1) (A z.val.2))) :=
  rankStopActualDeepMatched W p hW topology d q eq l hl h hh P free
    (rankStopActualWaveReadAt W p hW q P free globalLog hU hV topology d eq l
      data hζ hX horient legendre dlmf geom)
#print axioms rankStopActualWaveDeepAt

theorem RankStopWaveResult.ofChosen
    {Ω : Matrix (Fin 2) (Fin 2) ℂ} {prime : ℕ} [Fact prime.Prime]
    {order : ℕ} {poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ}
    {choice : MarkIndex I (PairIndex I) → ℤ} {x : MarkParam I (PairIndex I) → ℚ_[prime]}
    {Coord : Type*} {d : ℕ} {law valid : Coord → Prop}
    {supply : ∀ (b : ℕ), 0 < b → Coord → ∀ m : ℕ, 2 ≤ m → (PairIndex I → ℤ) →
      MvPolynomial (MarkIndex I (PairIndex I)) ℚ → (MarkIndex I (PairIndex I) → ℤ) →
      (MarkParam I (PairIndex I) → ℚ_[prime]) → Prop}
    (chosen : ∃ (b : ℕ) (hb : 0 < b), b = 100*d^(2*order)*(2*order) ∧
      ∃ coord, law coord ∧ valid coord ∧
      ∀ m hm a f c y, supply b hb coord m hm a f c y → RankStopWaveResult Ω prime order f c y)
    (build : ∀ b hb, b = 100*d^(2*order)*(2*order) → ∀ coord, law coord → valid coord →
      ∃ m hm a, supply b hb coord m hm a poly choice x) :
    RankStopWaveResult Ω prime order poly choice x := by
  obtain ⟨b,hb,eq,coord,h₁,h₂,ready⟩ := chosen
  obtain ⟨m,hm,a,h⟩ := build b hb eq coord h₁ h₂
  exact ready m hm a poly choice x h
#print axioms RankStopWaveResult.ofChosen
end Q484.Height
