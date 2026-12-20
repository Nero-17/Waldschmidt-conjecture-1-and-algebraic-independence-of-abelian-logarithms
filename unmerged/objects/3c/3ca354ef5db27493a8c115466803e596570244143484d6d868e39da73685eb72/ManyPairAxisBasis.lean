import Q484.JointCrystal.ManyPairAxisShift
import Q484.JointCrystal.ManyPairCommonAxes
import Q484.JointCrystal.ManyPairEndpointBasis
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Crystal
open WeierstrassCurve.Affine Q484.HeightFull
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 2400000
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S)
theorem manyPairAxisBasis
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option S → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField K Ω) [Normal K M] [DecidableEq M]
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode betti N x i t))
    (P : (Fin d → ZMod N) → ManyNodePoints E M N)
    (hp : ∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val) :
    ∃ β : ∀ i, killedBy N ((E i).baseChange M).Point ≃+ ZMod N × ZMod N,
      ∀ y i j, (β i).symm (manyPairAxisCol h N y i j) = P y i j := by
  obtain ⟨β,hβ⟩ := (manyPairCommonAxes betti N M ρ decode (fun i : Option S => i)).2
  refine ⟨β,fun y i j => Subtype.ext ?_⟩
  apply Point.map_injective (W' := E i) (IsScalarTower.toAlgHom K M Ω)
  exact (hβ i (manyPairAxisCol h N y i j)).trans (hp y i j).symm

theorem manyPairAxisEndpoint
    {L F K : Type} [Field L] [CharZero L] [Field F] [CharZero F] [DecidableEq F]
    [Algebra L F] [Field K] [CharZero K] [DecidableEq K] [Algebra L K]
    {G : Option S → Type} [∀ i, AddCommGroup (G i)]
    (W W' : Option S → WeierstrassCurve.Affine L) [∀ i, (W i).IsElliptic] [∀ i, (W' i).IsElliptic]
    (σ : F →ₐ[L] K) {N m : ℕ} [NeZero N]
    (v : ∀ i, killedBy (N*m) ((W i).baseChange K).Point ≃+ killedBy (N*m) (G i))
    (v' : ∀ i, killedBy (N*m) ((W' i).baseChange K).Point ≃+ killedBy (N*m) (G i))
    (card : ∀ i, Nat.card {P : G i // N • P = 0} = N^2)
    (β : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (β' : ∀ i, killedBy N ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (P : (Fin d → ZMod N) → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (P' : (Fin d → ZMod N) → ManyNodePoints (fun i => markedShort ((W' i).c₄/12) ((W' i).c₆/216)) F N)
    (hp : ∀ y i j, (β i).symm (manyPairAxisCol h N y i j) = P y i j)
    (hp' : ∀ y i j, (β' i).symm (manyPairAxisCol h N y i j) = P' y i j) :
    let target := fun i => manyPairEndpointBasis (W i) σ (v i) (β i) (card i)
    let ref := fun i => manyPairEndpointBasis (W' i) σ (v' i) (β' i) (card i)
    ∀ (y : Multiplicative (Fin d → ZMod N)) i j,
      manyPairEndpointLabel (W i) σ (v i) (P ((manyPairAxisPerm h N target ref).symm y).toAdd i j) =
        manyPairEndpointLabel (W' i) σ (v' i) (P' y.toAdd i j) := by
  intro target ref y i j
  rw [← hp,← hp']
  rw [← manyPairEndpointBasis_spec (W i) σ (v i) (β i) (card i),
    ← manyPairEndpointBasis_spec (W' i) σ (v' i) (β' i) (card i)]
  exact congrArg (fun z : killedBy N (G i) => z.val) (manyPairAxisPerm_col h N target ref y i j)
#print axioms manyPairAxisBasis
#print axioms manyPairAxisEndpoint
end
end Q484.JointCrystal
