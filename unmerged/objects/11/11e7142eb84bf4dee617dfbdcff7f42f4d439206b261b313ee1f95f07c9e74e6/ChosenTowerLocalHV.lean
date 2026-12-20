import Q484.HeightFull.ChosenTowerLocalRows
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
theorem chosenTowerLocalHV (M : ManyNodeVectorModel K)
    (W : WeierstrassCurve.Affine K)
    (φ : M.A.pointsOver F → WeierstrassCurve.Affine.Point (W.baseChange F))
    (base : G →+ (I → M.A.pointsOver F)) (pv : G →+ (I → M.E.ambientPoints F))
    (n : ℕ) (R Q : G) (hQ : N • (n • Q) = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (e : Fin d ≃ Col I (PairIndex I)) (a : Fin d → ZMod N)
    {L : Type} [NormedField L] [CharZero L] (σ : F →+* L)
    (D : PowerSeries L) (g₂ : K) (z : I → L) (params : MarkParam I (PairIndex I) → L)
    (hz : ∀ i, params (.inl (.inl (i,0))) = z i) :
    let U₀ := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let point := fun x => (⟨orbitMarkedPoint (n • Q) basis x,rankArchOrbitMem n Q basis x⟩ : U₀)
    let vec := ManyNodeVectorModel.vector M M β β pv
    let u := manyNodeDoubleRows (n • R) (n • Q) hQ basis β β e (rawWindowMoving W base φ vec) a
    let y := fun i r => σ (u i r)
    let W₁ := fun j : PairIndex I => fun v : M.E.ambientPoints F =>
      hValue (initialH D (σ (markedX (φ (M.E.project _ v)))) (σ (markedY (φ (M.E.project _ v))))
        (σ (rankArchTorusSectionBeta M.E M.e M.s M.c M.k v)) (σ (algebraMap K F g₂))) (z j.val.2)
    ∀ (h : I → U₀ →+ M.E.ambientPoints F)
      (proj : ∀ i x, M.E.project _ (h i x) = base x.val i)
      (agree : ∀ i x, h i x = pv x.val i),
    let V := fun j : PairIndex I => fun x : U₀ => W₁ j (h j.val.1 x)
    let valueH := fun j => V j (point (a ∘ e.symm))
    ∀ j, valueH j = hValue (initialH D (y j.val.1 0) (y j.val.1 1) (y j.val.1 2)
      (σ (algebraMap K F g₂))) (params (.inl (.inl (j.val.2,0)))) := by
  intro U₀ point vec u y W₁ h proj agree V valueH j
  obtain ⟨hx,hy,hb⟩ := chosenTowerLocalRows M W φ base pv n R Q hQ basis β e a h proj agree σ y
    (fun _ _ => rfl)
  rw [hz]
  exact chosenTowerLocalH σ D (algebraMap K F g₂)
    (fun v => markedX (φ (M.E.project _ v))) (fun v => markedY (φ (M.E.project _ v)))
    (rankArchTorusSectionBeta M.E M.e M.s M.c M.k) z
    (fun i => h i (point (a ∘ e.symm))) y hx hy hb j
#print axioms chosenTowerLocalHV
end Q484.Signed.Direct
