import Q484.JointCrystal.ManyPairCommonField
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Crystal
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField K Ω) [Normal K M] [DecidableEq M]
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode betti N x i t))

open WeierstrassCurve.Affine
noncomputable section
include decode in
theorem pairOrbitCommonN6 :
    ∃ P : (Q484.CrystalFull.Letter ι → ZMod N) → ManyNodePoints E M N,
      (∀ x i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P x i j).val =
        (manyNodeDecode betti N x i j).val) ∧
      ∀ {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter ι)
        (g : M ≃ₐ[K] M) y i j,
        let U := manyNodeBoxMatrix N h (ρ g)
        P ((curveBoxTransport U.val U.isUnit y) ∘ h.symm) i j =
          torsionTranslate N g (P (y ∘ h.symm) i j) := by
  choose p hp using manyPairDescend betti N M ρ decode
  let P : (Q484.CrystalFull.Letter ι → ZMod N) → ManyNodePoints E M N :=
    fun x i j => p i (manyNodeDecode betti N x i j)
  refine ⟨P,fun x i j => hp i _,?_⟩
  intro d h g y i j
  obtain ⟨Q,hQ,act⟩ := manyPairPoints betti N M ρ decode h
  have same (z : Fin d → ZMod N) : P (z ∘ h.symm) i j = Q z i j := by
    apply Subtype.ext
    apply Point.map_injective (W' := E i) (IsScalarTower.toAlgHom K M Ω)
    exact (hp i _).trans (hQ z i j).symm
  dsimp only
  rw [same,same]
  exact act g y i j
#print axioms pairOrbitCommonN6
end
end Q484.JointCrystal

