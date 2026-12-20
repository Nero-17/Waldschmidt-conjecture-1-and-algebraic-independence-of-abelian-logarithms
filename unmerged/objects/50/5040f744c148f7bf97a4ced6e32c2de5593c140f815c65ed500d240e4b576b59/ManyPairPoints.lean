import Q484.JointCrystal.ManyPairFixed
import Q484.JointCrystal.PureBoxDecode
import Q484.Crystal.AffineChart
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
theorem manyPairDescend (i : Option ι) (x : killedBy N ((E i).baseChange Ω).Point) :
    ∃ p : killedBy N ((E i).baseChange M).Point,
      Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) p.val = x.val := by
  have hx := manyPairCoords betti N M ρ decode i x
  have hn : N • x.val = 0 := x.property
  generalize x.val = P at hx hn ⊢
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some a b h =>
    let f := IsScalarTower.toAlgHom K M Ω
    let u : M := ⟨a,hx false⟩
    let v : M := ⟨b,hx true⟩
    have h' := ((E i).baseChange_nonsingular f.injective u v).mp h
    refine ⟨⟨Point.some u v h',?_⟩,rfl⟩
    change N • Point.some u v h' = 0
    apply Point.map_injective (W' := E i) f
    rw [map_nsmul,map_zero]
    exact hn

include decode in
theorem manyPairPoints {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter ι) :
    ∃ P : (Fin d → ZMod N) → ManyNodePoints E M N,
      (∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P y i j).val =
        (manyNodeDecode betti N (y ∘ h.symm) i j).val) ∧
      ∀ (g : M ≃ₐ[K] M) y i j,
        let U := manyNodeBoxMatrix N h (ρ g)
        P (curveBoxTransport U.val U.isUnit y) i j = torsionTranslate N g (P y i j) := by
  choose p hp using manyPairDescend betti N M ρ decode
  let P : (Fin d → ZMod N) → ManyNodePoints E M N :=
    fun y i j => p i (manyNodeDecode betti N (y ∘ h.symm) i j)
  refine ⟨P,fun y i j => hp i _,?_⟩
  intro g y i j
  obtain ⟨G,hG⟩ := AlgEquiv.restrictNormalHom_surjective Ω g
  change G.restrictNormal M = g at hG
  subst g
  dsimp only
  apply Subtype.ext
  let f := IsScalarTower.toAlgHom K M Ω
  have comm (a : ((E i).baseChange M).Point) :
      Point.map (W' := E i) f (G.restrictNormal M • a) =
        G • Point.map (W' := E i) f a := by
    cases a with
    | zero => rfl
    | some u v e =>
      exact Point.some.injEq _ _ _ _ _ _ |>.mpr
        ⟨G.restrictNormal_commutes M u,G.restrictNormal_commutes M v⟩
  apply Point.map_injective (W' := E i) f
  change Point.map (W' := E i) f (P (curveBoxTransport (manyNodeBoxMatrix N h (ρ (G.restrictNormal M))).val (manyNodeBoxMatrix N h (ρ (G.restrictNormal M))).isUnit y) i j).val =
    Point.map (W' := E i) f (G.restrictNormal M • (P y i j).val)
  rw [comm]
  unfold P f
  rw [hp,hp,pureBoxTransport,decode]
  rfl

#print axioms manyPairDescend
#print axioms manyPairPoints
end
end Q484.JointCrystal
