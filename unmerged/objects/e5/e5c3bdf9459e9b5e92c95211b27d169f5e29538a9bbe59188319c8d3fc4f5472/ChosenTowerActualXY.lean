import Q484.HeightFull.ChosenTowerLocalRows
import Q484.HeightFull.RankArchGeneratedSigma
import Q484.HeightComplex.RankArchDiskLong
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Geometry Q484.JointCrystal.ManyNodeVectorModel CategoryTheory AlgebraicGeometry Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
variable {I G F K : Type} [LinearOrder I] [Fintype I] [AddCommGroup G]
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N d : ℕ} [NeZero N]

open Q484.HeightDisk
theorem chosenTowerActualXY (M : ManyNodeVectorModel K)
    (g₂ g₃ : K) [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (φ : M.A.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (base : G →+ (I → M.A.pointsOver F)) (pv : G →+ (I → M.E.ambientPoints F))
    (n : ℕ) (R Q : G) (hQ : N • (n • Q) = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (e : Fin d ≃ Col I (PairIndex I)) (a : Fin d → ZMod N)
    (f : F →+* ℂ) (S : ℂ → ℂ) (lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ)
    (data : MarkedArchSigmaData f (algebraMap K F g₂) (fun b => markedX b) (fun b => markedY b) S lg)
    (Λ : PeriodPair) (ex : data.X = Λ.weierstrassP) (ey : data.Y = Λ.derivWeierstrassP)
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
    (σ : F →+* L) (E : WeierstrassCurve L) [E.IsElliptic]
    (s4 : σ ((markedShort g₂ g₃).baseChange F).a₄ = -E.c₄/48)
    (s6 : σ ((markedShort g₂ g₃).baseChange F).a₆ = -E.c₆/864) :
    let V := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let point := orbitMarkedPoint (n • Q) basis (a ∘ e.symm)
    let P := rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ E
      (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
    let Y := fun i => P (φ (base point i))
    let vec := ManyNodeVectorModel.vector M M β β pv
    let values := manyNodeDoubleRows (n • R) (n • Q) hQ basis β β e
      (rawWindowMoving (markedShort g₂ g₃) base φ vec) a
    ∀ (h : I → V →+ M.E.ambientPoints F)
      (proj : ∀ i x, M.E.project _ (h i x) = base x.val i)
      (agree : ∀ i x, h i x = pv x.val i)
      (nz : ∀ i, base point i ≠ 0),
    (∀ i, ∃ w, S w ≠ 0 ∧ f (values i 0) = Λ.weierstrassP w ∧ f (values i 1) = Λ.derivWeierstrassP w) ∧
    (∀ i, σ (values i 0) = affineCoords E.toAffine (Y i) false + E.b₂/12) ∧
    (∀ i, σ (values i 1) = 2*affineCoords E.toAffine (Y i) true +
      E.a₁*affineCoords E.toAffine (Y i) false + E.a₃) := by
  intro V point P Y vec values h proj agree nz
  obtain ⟨hx,hy,_⟩ := chosenTowerLocalRows M (markedShort g₂ g₃) φ base pv n R Q hQ basis β e a
    h proj agree (RingHom.id F) values (fun _ _ => rfl)
  have hx' (i : I) : values i 0 = markedX (φ (base point i)) := by
    have hh := hx i
    rw [proj] at hh
    exact hh
  have hy' (i : I) : values i 1 = markedY (φ (base point i)) := by
    have hh := hy i
    rw [proj] at hh
    exact hh
  have hn (i : I) : φ (base point i) ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr (nz i)
  have spec := rankArchDiskLong_spec ((markedShort g₂ g₃).baseChange F) σ E
      (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [hx',hy',← ex,← ey]
    exact ⟨_,data.nz _ _ (data.law _) (hn i),data.hp _ _ (data.law _) (hn i),
      data.hy _ _ (data.law _) (hn i)⟩
  · intro i
    rw [hx']
    exact spec.2.1 _ (hn i)
  · intro i
    rw [hy']
    exact spec.2.2 _ (hn i)
#print axioms chosenTowerActualXY
end Q484.Signed.Direct
