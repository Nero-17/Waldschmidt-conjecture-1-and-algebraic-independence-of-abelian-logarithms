import Q484.HeightFull.RankExternalFineLow
import Q484.HeightFull.RankFineTensorHeight
import Q484.HeightFull.RankFineSplit
namespace Q484.Height
open scoped TensorProduct
open Q484.HeightFull Q484.HeightGrid Q484.Signed Q484.Crystal Q484.Mixed Q484.Main
open scoped Classical
local instance rankStopWaveEmptyPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [IsEmpty I] [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
theorem rankStopWaveEmpty (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (basis : Module.Basis I ℤ
      ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (hp : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (P i) = basis i)
    {b h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]} (hn : BernardiNormalized b h) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
    letI compact := rankStandardTopologyCompact W p hW
    letI sep := rankStandardTopology W p rfl
    let φ := rankFineNatural p.val ((rankFineLimitMap p.val (bernardiFibre W p)).comp (bernardiActualPoint W p.val))
    let G := (W.map (Int.castRingHom ℚ)).Point
    ∃ B : (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] ℚ_[p.val],
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B x.val y.val = 0) → x = 0 := by
  have low := rank_external_fine_low W p hW addition localLog lattice sigma P basis hp
  obtain ⟨d,hd,_⟩ := rankFineSplit p.val basis P hp
  refine ⟨rankFineTensorForm p.val 0 d,rankFineTensorHeight p.val basis P hp hn 0
    (fun i => isEmptyElim i) d hd,?_⟩
  intro x _
  apply Subtype.ext
  exact Submodule.mem_bot.mp (low.1 ▸ x.property : x.val ∈ (⊥ : Submodule ℤ_[p.val] _))

#print axioms rankStopWaveEmpty
end Q484.Height
