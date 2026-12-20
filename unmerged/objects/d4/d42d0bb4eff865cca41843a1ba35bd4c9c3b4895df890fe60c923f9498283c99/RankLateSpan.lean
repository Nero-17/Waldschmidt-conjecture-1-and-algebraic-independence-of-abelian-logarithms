import Q484.HeightFull.RankLateJoint
import Q484.HeightFull.RankTensorPolar
import Q484.HeightFull.RankFineRestrictionSpan
import Q484.HeightFull.Rank63LateRead
import Q484.HeightFull.RankExternalJoint
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankLateSpanPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
open Q484.Local Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical Q484.Mixed
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000
def RankSpanStatement {G I T F : Type} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    [Field T] [Field F] [Algebra F T] [Algebra ℚ_[p] T]
    (P : I → G) (q : G →+ ℚ_[p]) (B : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (linear : (ℚ_[p] ⊗[ℤ] G) →ₗ[ℚ_[p]] ℚ_[p]) : Prop :=
        ∀ {J : Type} [LinearOrder J] [Fintype J] [Nonempty J] (pivot : Option J ≃ I),
        let b := fun i => (1 : ℚ_[p]) ⊗ₜ[ℤ] P i
        let v := fun i => b (pivot (some i)) -
          (linear (b (pivot (some i))) / linear (b (pivot none))) • b (pivot none)
        let M := Matrix.of fun i j => algebraMap ℚ_[p] T (B (v i) (v j))
        let D := IntermediateField.adjoin F (Set.range fun i => algebraMap ℚ_[p] T (q (P i)))
        linear (b (pivot none)) ≠ 0 ∧ LinearIndependent ℚ_[p] v ∧
        Submodule.span ℚ_[p] (Set.range v) =
          Submodule.span ℚ_[p] (Set.range b) ⊓ LinearMap.ker linear ∧
        (∃ basis : Module.Basis J ℚ_[p] ↥(Submodule.span ℚ_[p] (Set.range b) ⊓
            LinearMap.ker linear : Submodule ℚ_[p] (ℚ_[p] ⊗[ℤ] G)),
          ∀ i, (basis i).val = v i) ∧
        AlgebraicIndependent D (fun z : PairIndex J => M z.val.1 z.val.2) ∧
        Transcendental D M.det

theorem rank_late_span (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P) :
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
      (∀ {U : Set (bernardiFibre W p)} {V : Set ℚ_[p.val]}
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
      ∃ (z t : I → ℂ) (gamma₀ : PairIndex I → ℂ),
      let B := twistLiftColumns z t
      let d := Fintype.card (MarkWord I (PairIndex I) (2*r))
      let w := twistStoppedVector row col 1 Ω B gamma₀ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∀ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop →
        (∀ᶠ l in atTop, ∀ i < j l,
          cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
          stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) →
        (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) →
        let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∀ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) →
          (∀ t, NeZero (seq t ^ (2*r))) → (∀ t, q t ∣ seq t ^ (2*r)) →
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) →
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*r) w)
              (forms t) (pool t) p.val (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) →
          MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
          ChosenOrbitSequence row col r f a p.val x seq) →
      let G := (W.map (Int.castRingHom ℚ)).Point
      ∃ (B : LinearMap.BilinForm ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G))
        (linear : (ℚ_[p.val] ⊗[ℤ] G) →ₗ[ℚ_[p.val]] ℚ_[p.val]),
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x) ∧
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        RankSpanStatement (F:=F) (T:=T) P q B linear) := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  obtain ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,run⟩ :=
    rank_late_joint W p hW addition localLog lattice sigma P free

  refine ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,?_⟩
  intro U V hU hV L _ _ _ A E plane _ s c data hz hX hor leg dlmf f R₀ short geom
  obtain ⟨B,linear,hB,hlinear⟩ := rankTensorPolar hn q
  refine ⟨B,linear,hB,hlinear,?_⟩
  intro T F _ _ _ _ _ _ _ _
  unfold RankSpanStatement
  intro J _ _ _ pivot
  have hi := run hU hV data hz hX hor leg dlmf geom (T:=T) (F:=F)
  exact rankFineRestrictionSpan P (heightPolar h) q hn.polar.1 hi pivot
    (fun i => (1 : ℚ_[p.val]) ⊗ₜ[ℤ] P i) B linear
    (fun i j => hB (P i) (P j)) (fun i => hlinear (P i))

#print axioms rank_late_span
end Q484.Height


