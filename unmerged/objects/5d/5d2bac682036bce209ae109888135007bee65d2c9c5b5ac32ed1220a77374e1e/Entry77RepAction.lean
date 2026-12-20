import Q484.Katz.Entry77CMSchemeLocal
import Q484.HeightFull.VectorCubicPresentation
namespace Q484.Katz
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.JointCrystal
open Q484.Projection.ProjectiveChart Q484.Height Q484.HeightFull WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Topology Classical
attribute [local instance] sectionAlgebra
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]

open Q484.AddChange Q484.Local
variable {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K)
    (W : WeierstrassCurve.Affine K) [(W.baseChange L).IsElliptic]
    (b : A.pointsOver L ≃+ (W.baseChange L).Point) (rep : VectorCubicRep e b)
include rep in
theorem entry77RepAction :
    (letI := weierstrassAction W L
     ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y) ∧
    ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1] := by
  have hb := (vectorCubicRepChart e b rep).1
  constructor
  · letI := weierstrassAction W L
    intro g v
    cases h : b v with
    | zero =>
      have hv : v = 0 := b.injective (h.trans (map_zero b).symm)
      rw [hv,smul_zero,map_zero]
      rfl
    | some x y p =>
      obtain ⟨hv,hx,hy⟩ := hb v x y p h
      cases h' : b (g • v) with
      | zero =>
        have hf : g • v = 0 := b.injective (h'.trans (map_zero b).symm)
        have hv0 : v = 0 := (smul_eq_zero_iff_eq g).mp hf
        rw [hv0,map_zero] at h
        cases h
      | some a d q =>
        obtain ⟨hv',ha,hd⟩ := hb (g • v) a d q h'
        have ex : a = g x := by
          rw [← ha,← hx]
          exact (change_eval g.toAlgHom _ v.toMul hv hv' (hyperplaneEq e 2 0)).symm
        have ey : d = g y := by
          rw [← hd,← hy]
          exact (change_eval g.toAlgHom _ v.toMul hv hv' (hyperplaneEq e 2 1)).symm
        clear ha hd
        subst a d
        rfl
  · intro z x y h eq
    obtain ⟨hy,hx,hy'⟩ := hb z x y h eq
    refine ⟨hy,?_⟩
    funext j
    fin_cases j
    · exact hx
    · exact hy'
    · change pivotRatios e 2 z hy 2 = 1
      unfold pivotRatios
      rw [ratio_diag,map_one,map_one,map_one]
#print axioms entry77RepAction
end Q484.Katz
