import Q484.HeightFull.RankStopSectionTorus
import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.Height.MarkedUnit Q484.Signed.Direct
open scoped Classical
variable {I G B F K : Type} [LinearOrder I] [AddCommGroup G] [AddCommGroup B]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N d : ℕ} [NeZero N]
set_option maxHeartbeats 1600000

theorem rankArchGeneratedTor (W : WeierstrassCurve.Affine K) (b : I → B)
    (φ : B ≃+ (W.baseChange F).Point)
    {T : PairIndex I → Type} [∀ j, AddCommGroup (T j)]
    (p : ∀ j, T j →+ B) (κ : ∀ j, (p j).ker ≃+ Additive Fˣ)
    (S : ∀ j, B → T j) (hs : ∀ j x, p j (S j x) = x)
    (fT : ∀ j, G →+ T j) (n : ℕ) (R Q : G) (hQ : N • Q = R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (perm : Fin d ≃ Col I (PairIndex I)) :
    let pair := fun i (k : upperMarks i) => (⟨(i,k.val),k.property⟩ : PairIndex I)
    let tor := manyNodeDoubleRows (n • R) (n • Q) (show N • (n • Q) = n • R by rw [smul_comm,hQ])
      basis coords coords perm (rawWindowTorus W (fun i (k : upperMarks i) => b k.val) φ
        (fun r z _ y => hpMarkedTor (J := upperMarks (I := I)) (T := fun i k => T (pair i k))
          (fun i k => p (pair i k)) (fun i k => κ (pair i k))
          (fun i k => S (pair i k)) (fun i k => hs (pair i k))
          (fun i k => fT (pair i k)) r z (fun _ => y)))
    let scale := fun i => -2*markedX (φ (b i))/markedY (φ (b i))
    let ρ := fun j : PairIndex I => fun x : G =>
      scale j.val.2 * (markedCoordinate (p j) (κ j) (S j) (hs j) (fT j x) : F)
    ∀ a j s, tor a j s = let y := ρ j (orbitMarkedPoint (n • Q) basis (a ∘ perm.symm))
      if s then y else y⁻¹ := by
  intro pair tor scale ρ a j s
  have h := rankStopTowerTorus (T := fun i k => T (pair i k)) W
    (fun i (k : upperMarks i) => b k.val) φ (fun i k => p (pair i k))
    (fun i k => κ (pair i k)) (fun i k => S (pair i k)) (fun i k => hs (pair i k))
    (fun i k => fT (pair i k)) n R Q hQ basis coords perm a j s
  have eq : gridParameter W (φ (b j.val.2)) = scale j.val.2 := by
    unfold scale gridParameter
    cases φ (b j.val.2) <;> rfl
  refine h.trans ?_
  dsimp only [rawWindowRho,ρ]
  rw [eq]
#print axioms rankArchGeneratedTor
end Q484.HeightFull
