import Q484.HeightFull.RankStopWaveFinishJoint
import Q484.HeightFull.RankActualRegulator
import Q484.HeightFull.RankLateSpan
import Q484.HeightFull.RankStopWaveJoint
import Q484.HeightFull.RankFineTensorPair
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankStopWaveFinishAllPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [Nonempty I] [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
open Q484.Local Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical Q484.Mixed
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency true

theorem rank_stop_wave_finish_all (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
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
    RankStopWaveFinishGeometry W p hW q P U V R l data →
      (
      letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
      letI compact := rankStandardTopologyCompact W p hW
      letI sep := rankStandardTopology W p rfl
      let G := (W.map (Int.castRingHom ℚ)).Point
      let φ := rankFineNatural p.val ((rankFineLimitMap p.val (bernardiFibre W p)).comp (bernardiActualPoint W p.val))
      ∃ B : (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] ℚ_[p.val],
        (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
        ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B x.val y.val = 0) → x = 0) ∧
      let G := (W.map (Int.castRingHom ℚ)).Point
      ∃ (B : LinearMap.BilinForm ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G))
        (linear : (ℚ_[p.val] ⊗[ℤ] G) →ₗ[ℚ_[p.val]] ℚ_[p.val]),
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x) ∧
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
          (fun z : PairIndex I => algebraMap ℚ_[p.val] T
            (heightPolar h (P z.val.1) (P z.val.2)))) ∧
        RankRegulatorStatement F T P q h ∧
        RankSpanStatement (F:=F) (T:=T) P q B linear) := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  have topology : ∀ q, top q = rankProjectiveTopology W q := fun _ => rfl
  letI grp : ∀ q, IsTopologicalAddGroup (bernardiFibre W q) :=
    fun q => rankStandardTopologyGroup W q rfl (addition W q hW)
  letI compact : ∀ q, CompactSpace (bernardiFibre W q) :=
    fun q => rankStandardTopologyCompact W q hW
  letI sep : ∀ q, TotallySeparatedSpace (bernardiFibre W q) :=
    fun q => rankStandardTopology W q rfl
  have free : LinearIndependent ℤ P := by
    apply LinearIndependent.of_comp (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ
    rw [show (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ ∘ P = ⇑basis from funext hp]
    exact basis.linearIndependent
  obtain ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,run⟩ :=
    rank_stop_wave_finish_joint W p hW addition localLog lattice sigma P free
  refine ⟨e,he,ea,R,d,q,l,h,hq,hl,hn,hu,hL,?_⟩
  intro U V hU hV L _ _ _ A E plane _ s c data hz hX hor leg dlmf geom
  constructor
  · obtain ⟨log,cont,left,eq⟩ := hL
    letI : Module.Finite ℤ (W.map (Int.castRingHom ℚ)).Point :=
      Module.Finite.iff_addGroup_fg.mpr inferInstance
    letI : Finite (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point) :=
      Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
    have hi := run hU hV data hz hX hor leg dlmf geom (T := ℚ_[p.val]) (F := ℚ)
    let i₀ := Classical.arbitrary I
    let reindex : Option {i : I // i ≠ i₀} ≃ I := {
      toFun := fun i => i.elim i₀ Subtype.val
      invFun := fun i => if h : i ≠ i₀ then some ⟨i,h⟩ else none
      left_inv := by
        rintro (_ | ⟨i,hi⟩)
        · simp
        · simp [hi]
      right_inv := by
        intro i
        by_cases hi : i ≠ i₀
        · simp [hi]
        · simp [not_ne_iff.mp hi] }
    obtain ⟨B,h',entries,hxy,hj⟩ := rankFineEntriesEquiv P q hn hi reindex
    let basis' := basis.reindex reindex.symm
    have hp' (i) : (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ ((P ∘ reindex) i) = basis' i := by
      simpa only [Function.comp_apply,basis',Module.Basis.reindex_apply,Equiv.symm_symm] using hp (reindex i)
    obtain ⟨D,ef,_,nd⟩ := rankFineTensorJoint p.val basis' (P ∘ reindex) hp' (bernardiActualPoint W p.val)
      (bernardiActualPoint_injective W p.val) e log cont he left q eq B h' entries hj
    have heq := rankFineTensorHeight p.val basis' (P ∘ reindex) hp' hn B
      (fun i k => (entries i k).trans (hxy i k)) D ef
    exact ⟨rankFineTensorForm p.val B D,heq,nd⟩
  obtain ⟨B,linear,hB,hlinear⟩ := rankTensorPolar hn q
  refine ⟨B,linear,hB,hlinear,?_⟩
  intro T F _ _ _ _ _ _ _ _
  have independent := run hU hV data hz hX hor leg dlmf geom (T:=T) (F:=F)
  refine ⟨independent, ?_, ?_⟩
  · obtain ⟨b,hb,_⟩ := rankPositiveBasis ℚ_[p.val] basis P hp
    obtain ⟨B',linear',heB,hef,result⟩ :=
      rankPencilBasis b P (heightPolar h) q hn.polar.1 independent
    obtain ⟨allB,allf⟩ := rankHeightCompat b P hb basis hp hn q B' linear' heB hef
    exact ⟨b,B',linear',hb,allB,allf,result⟩
  unfold RankSpanStatement
  intro J _ _ _ pivot
  have hi := run hU hV data hz hX hor leg dlmf geom (T:=T) (F:=F)
  exact rankFineRestrictionSpan P (heightPolar h) q hn.polar.1 hi pivot
    (fun i => (1 : ℚ_[p.val]) ⊗ₜ[ℤ] P i) B linear
    (fun i j => hB (P i) (P j)) (fun i => hlinear (P i))

#print axioms rank_stop_wave_finish_all
end Q484.Height

