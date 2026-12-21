import Q484.HeightFull.RankArchGeneratedTor
import Q484.HeightFull.RankArchTorusSubgroup
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Height.MarkedUnit Q484.Signed.Direct
open scoped Classical
variable {I G B F K : Type} [LinearOrder I] [AddCommGroup G] [AddCommGroup B]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N d : ℕ} [NeZero N]
set_option maxHeartbeats 1600000

theorem rankArchGeneratedUTor (W : WeierstrassCurve.Affine K) (b : I → B)
    (φ : B ≃+ (W.baseChange F).Point)
    {T : PairIndex I → Type} [∀ j, AddCommGroup (T j)]
    (p : ∀ j, T j →+ B) (κ : ∀ j, (p j).ker ≃+ Additive Fˣ)
    (S : ∀ j, B → T j) (hs : ∀ j x, p j (S j x) = x)
    (fT : ∀ j, G →+ T j) (n : ℕ) (R Q : G) (hQ : N • Q = R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (perm : Fin d ≃ Col I (PairIndex I))
    (U : AddSubgroup G) (hT : killedBy N G ≤ U) (hr : R ∈ U) (hq : Q ∈ U) :
    let pair := fun i (k : upperMarks i) => (⟨(i,k.val),k.property⟩ : PairIndex I)
    let tor := manyNodeDoubleRows (n • R) (n • Q) (show N • (n • Q) = n • R by rw [smul_comm,hQ])
      basis coords coords perm (rawWindowTorus W (fun i (k : upperMarks i) => b k.val) φ
        (fun r z _ y => hpMarkedTor (J := upperMarks (I := I)) (T := fun i k => T (pair i k))
          (fun i k => p (pair i k)) (fun i k => κ (pair i k))
          (fun i k => S (pair i k)) (fun i k => hs (pair i k))
          (fun i k => fT (pair i k)) r z (fun _ => y)))
    let R' : U := ⟨R,hr⟩
    let Q' : U := ⟨Q,hq⟩
    let hQ' : N • Q' = R' := Subtype.ext hQ
    let basis' := rankArchTorusBasis U hT basis
    let fT' := fun j => (fT j).comp U.subtype
    let tor' := manyNodeDoubleRows (n • R') (n • Q') (show N • (n • Q') = n • R' by rw [smul_comm,hQ'])
      basis' coords coords perm (rawWindowTorus W (fun i (k : upperMarks i) => b k.val) φ
        (fun r z _ y => hpMarkedTor (J := upperMarks (I := I)) (T := fun i k => T (pair i k))
          (fun i k => p (pair i k)) (fun i k => κ (pair i k))
          (fun i k => S (pair i k)) (fun i k => hs (pair i k))
          (fun i k => fT' (pair i k)) r z (fun _ => y)))
    tor = tor' := by
  intro pair tor R' Q' hQ' basis' fT' tor'
  funext a j s
  refine (rankArchGeneratedTor W b φ p κ S hs fT n R Q hQ basis coords perm a j s).trans ?_
  exact (rankArchGeneratedTor W b φ p κ S hs fT' n R' Q' hQ' basis' coords perm a j s).symm

#print axioms rankArchGeneratedUTor
end Q484.HeightFull
