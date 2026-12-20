import Q484.HeightFull.RankStopPickedFineAt
import Q484.HeightFull.RankExternalFineLow
import Q484.HeightFull.RankFineSplit
import Q484.HeightFull.RankStopPickedJointAt
import Q484.HeightFull.RankFineTensorPair
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankStopFineAllAtPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
open Q484.Local Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical Q484.Mixed
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

theorem rank_stop_fine_all_at (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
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
      ((Nontrivial I → ∀ goal : Prop, (∀ {U : Set (bernardiFibre W p)} {V : Set ℚ_[p.val]}
    (hU : U ∈ 𝓝 0) (hV : V ∈ 𝓝 0)
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {plane : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion plane]
    {s : ∀ i, standardObject A plane i ⟶ E.total} {c : L}
    (data : MarkedArchClassical E plane s c (algebraMap ℚ L ((W.c₄ : ℚ)/12)))
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hX : data.X = FW.wp data.periods)
    (horient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime),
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
      let Ω := twistPeriods data.Λ data.quasi
      let row := fun j : PairIndex I => j.val.1
      let col := fun j : PairIndex I => j.val.2
      let x := rank63Frame W p.val R₀ l q P m
      ∀ [Nonempty (MarkParam I (PairIndex I))],
      ∀ f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
      ∀ a : MarkIndex I (PairIndex I) → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ r : ℕ, 0 < r → ∀ c : (Fin (2*r) → Col I (PairIndex I)) → ℚ,
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r Ω.adjugate y) = Ω.adjugate.det ^ r * aeval y f) →
      ∃ (ε : ℂ) (z t : I → ℂ) (gamma₀ : PairIndex I → ℂ),
      let B := twistLiftColumns z t
      let d := Fintype.card (MarkWord I (PairIndex I) (2*r))
      let w := twistStoppedVector row col ε Ω B gamma₀ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
        (∀ᶠ l in atTop, ∀ i < j l,
          cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
          stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
        (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) ∧
        let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) ∧
          (∀ t, NeZero (seq t ^ (2*r))) ∧ (∀ t, q t ∣ seq t ^ (2*r)) ∧
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) ∧
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*r) w)
              (forms t) (pool t) p.val (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) ∧
          RankStopStable row col ε r w (cutoff b₀) j (level b₀ d) ∧
          ChosenOrbitSequenceAt row col r f a p.val x seq) → goal) → goal) →
      letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
      letI compact := rankStandardTopologyCompact W p hW
      letI sep := rankStandardTopology W p rfl
      let G := (W.map (Int.castRingHom ℚ)).Point
      let φ := rankFineNatural p.val ((rankFineLimitMap p.val (bernardiFibre W p)).comp (bernardiActualPoint W p.val))
      ∃ B : (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] ℚ_[p.val],
        (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
        ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B x.val y.val = 0) → x = 0) := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  rcases subsingleton_or_nontrivial I with low | high
  · letI := low
    have free : LinearIndependent ℤ P := by
      apply LinearIndependent.of_comp (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ
      rw [show (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ ∘ P = ⇑basis from funext hp]
      exact basis.linearIndependent
    obtain ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,_⟩ :=
      rank_external_joint W p hW addition localLog lattice sigma P free
    refine ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,?_⟩
    intro _
    letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
    letI compact := rankStandardTopologyCompact W p hW
    letI sep := rankStandardTopology W p rfl
    intro G φ
    letI : Module.Finite ℤ (W.map (Int.castRingHom ℚ)).Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
    letI : Finite (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point) :=
      Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
    have hk : LinearMap.ker φ = ⊥ :=
      (rank_external_fine_low W p hW addition localLog lattice sigma P basis hp).1
    obtain ⟨B,_,_,he',hp',_⟩ := rankPair (Pi.basisFun ℚ_[p.val] I) P (heightPolar h) q hn.polar.1
    obtain ⟨D,ef,_⟩ := rankFineSplit p.val basis P hp
    have entries (i j : I) : B (Pi.single i 1) (Pi.single j 1) = heightPolar h (P i) (P j) := by
      simpa only [Pi.basisFun_apply] using (he' i j).trans (hp' i j)
    refine ⟨rankFineTensorForm p.val B D,rankFineTensorHeight p.val basis P hp hn B entries D ef,?_⟩
    intro x _
    have hx := (show LinearMap.ker φ ≤ ⊥ from le_of_eq hk) x.property

    exact Subtype.ext (show x.val = 0 from hx)
  · letI := high
    obtain ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,run⟩ :=
      rank_stop_picked_fine_at W p hW addition localLog lattice sigma P basis hp
    refine ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,?_⟩
    intro supply
    exact supply high _ @run

#print axioms rank_stop_fine_all_at
end Q484.Height



