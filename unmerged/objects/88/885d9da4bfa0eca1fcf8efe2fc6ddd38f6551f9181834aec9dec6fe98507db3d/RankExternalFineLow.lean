import Q484.HeightFull.RankExternalJoint
import Q484.HeightFull.RankFineTensorLow
namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid Q484.Signed Q484.Crystal Q484.Mixed Q484.Main
open scoped Classical
local instance rankFineTensorPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [Subsingleton I] [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
theorem rank_external_fine_low (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (basis : Module.Basis I ℤ
      ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (hp : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (P i) = basis i) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
    letI compact := rankStandardTopologyCompact W p hW
    letI sep := rankStandardTopology W p rfl
    let φ := rankFineNatural p.val ((rankFineLimitMap p.val (bernardiFibre W p)).comp (bernardiActualPoint W p.val))
    LinearMap.ker φ = ⊥ ∧ ∀ (B : LinearMap.ker φ → LinearMap.ker φ → ℚ_[p.val])
      (v : Empty → LinearMap.ker φ), (Matrix.of fun i k => B (v i) (v k)).det = 1 := by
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
    rank_external_joint W p hW addition localLog lattice sigma P free
  obtain ⟨log,cont,left,eq⟩ := hL
  letI : Module.Finite ℤ (W.map (Int.castRingHom ℚ)).Point :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  letI : Finite (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  exact rankFineTensorLow p.val basis P hp (bernardiActualPoint W p.val)
    (bernardiActualPoint_injective W p.val) e log cont he left
#print axioms rank_external_fine_low
end Q484.Height

