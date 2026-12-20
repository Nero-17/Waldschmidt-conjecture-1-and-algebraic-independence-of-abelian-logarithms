import Q484.HeightFull.Rank63JointGeometry
import Q484.HeightFull.Rank63JointCofinal
import Q484.HeightFull.RankExternalRegulator
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct
open Q484.HeightFull PowerSeries Topology Q484.Mixed
def rank63Geometry (row col : J → I) (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p]) : Prop :=
  ∃ (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ), Ω.adjugate.det ≠ 0 ∧
    ∀ r : ℕ, 0 < r →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := twistStoppedVector row col 1 Ω B γ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∀ j : ℕ → ℕ, (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) →
        let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∀ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) →
          (∀ t, NeZero (seq t ^ (2*r))) → (∀ t, q t ∣ seq t ^ (2*r)) →
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) →
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
              (forms t) (pool t) p (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) →
          MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
          ∀ (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ),
            ChosenOrbitSequence row col r f a p x seq
end Q484.Height
namespace Q484.Height
open Q484.HeightFull PowerSeries Filter Topology Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical
local instance rankExternalGeometryPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Nonempty I]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem rank_external_geometry (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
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
      ((∀ A : I → (W.map (Int.castRingHom ℚ)).Point, LinearIndependent ℤ A →
        ∃ m : ℕ, 0 < m ∧ rank63Geometry (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
          p.val (rank63Frame W p.val R₀ l q A m)) →
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        RankRegulatorStatement F T P q h) := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  obtain ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,run⟩ :=
    rank_external_regulator W p hW addition localLog lattice sigma P basis hp
  refine ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,?_⟩
  intro geom T F _ _ _ _ _ _ _ _
  have free : LinearIndependent ℤ P := by
    apply LinearIndependent.of_comp (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ
    rw [show (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ ∘ P = ⇑basis from funext hp]
    exact basis.linearIndependent
  apply run
  apply rank63FrameCofinal W p.val (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) l q P free
  intro A hA
  obtain ⟨m,hm,Ω,B,γ,hΩ,g⟩ := geom A hA
  exact ⟨m,hm,rank63Batch.ofGeometry _ _ Ω B γ p.val _ hΩ g⟩

#print axioms rank_external_geometry
end Q484.Height
