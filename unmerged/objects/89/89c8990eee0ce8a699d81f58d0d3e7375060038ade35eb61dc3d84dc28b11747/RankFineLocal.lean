import Q484.HeightFull.RankFineLimitLinear
import Q484.HeightFull.RankFineActualJoint
import Q484.HeightFull.RankFineOpen
namespace Q484.Height
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {I X T G : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup X] [AddCommGroup G] [AddCommGroup T] [Module ℤ_[p] T]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]

noncomputable def rankFineLocal (P : I → G) (actualPoint : G →+ X)
    (j : T →+ X) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0) :=
  rankFineActual P actualPoint (rankFineLimitMap p X)
    (rankFineTorsion ((rankFineLimitMap p X).comp j) primary)

theorem rankFineLocal_free (P : I → G) (actualPoint : G →+ X)
    (j : T →+ X) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0) (i : I) :
    rankFineLocal p P actualPoint j primary (Pi.single i 1,0) =
      rankFineLimitMap p X (actualPoint (P i)) :=
  rankFineActual_free P actualPoint _ _ i

theorem rankFineLocal_torsion (P : I → G) (actualPoint : G →+ X)
    (j : T →+ X) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0) (t : T) :
    rankFineLocal p P actualPoint j primary (0,t) = rankFineLimitMap p X (j t) :=
  rankFineActual_torsion P actualPoint (rankFineLimitMap p X)
    (rankFineTorsion ((rankFineLimitMap p X).comp j) primary) t

variable [Finite T] [TotallySeparatedSpace X]

theorem rankFineLocalJoint {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]
    (P : Option I → G) (actualPoint : G →+ X)
    (e : ℚ_[p] → X) (localLog : X →+ ℚ_[p]) (hc : Continuous localLog)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, localLog (e u) = u)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (q : G →+ ℚ_[p]) (hq : q = localLog.comp actualPoint)
    (B : LinearMap.BilinForm ℚ_[p] (Option I → ℚ_[p])) (h : Sym2 (Option I) → ℚ_[p])
    (entries : ∀ i k, B (Pi.single i 1) (Pi.single k 1) = h s(i,k))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap ℚ_[p] L (q (P i)))
      (fun z => algebraMap ℚ_[p] L (h z)))) :
    let φ := rankFineLocal p P actualPoint j primary
    let J := rankFineMap p (Option I) T
    ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B (J x.val) (J y.val) = 0) → x = 0 := by
  obtain ⟨H,_,hH,chart⟩ := rankFineOpen e localLog he hl
  exact rankFineActualJoint P actualPoint H hH.index_ne_zero localLog chart j hj primary
    (rankFineLimitMap p X) (rankFineLimitContinuous p X) (rankFineLimitSurjective p X).denseRange
    (rankFineLimitProj p X) (rankFineLimitLinear p X localLog hc)
    (rankFineLimitLinear_apply p X localLog hc) q hq B h entries hi

#print axioms rankFineLocalJoint
end Q484.Height
