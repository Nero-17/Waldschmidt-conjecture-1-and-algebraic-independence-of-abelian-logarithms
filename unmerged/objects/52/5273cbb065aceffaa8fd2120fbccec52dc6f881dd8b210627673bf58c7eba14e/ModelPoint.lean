import Q484.Height.WeierstrassAction
import Q484.Crystal.AffineChart

namespace Q484.Signed
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
open scoped Classical

theorem cm_model_elliptic {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : WeierstrassCurve.Affine K) (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (e : V.baseChange F = W) : V.IsElliptic := by
  have h := W.isUnit_Δ.ne_zero
  rw [← e] at h
  change (V.map (algebraMap K F)).Δ ≠ 0 at h
  rw [WeierstrassCurve.map_Δ] at h
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  intro hz
  exact h (by rw [hz, map_zero])

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {ι : Type*}

theorem cm_model_points (W : WeierstrassCurve.Affine F) (P : ι → W.Point)
    (K : IntermediateField ℚ F)
    (h1 : W.a₁ ∈ K) (h2 : W.a₂ ∈ K) (h3 : W.a₃ ∈ K)
    (h4 : W.a₄ ∈ K) (h6 : W.a₆ ∈ K)
    (hp : ∀ i b, affineCoords W (P i) b ∈ K) :
    ∃ (V : WeierstrassCurve.Affine K) (e : V.baseChange F = W) (Q : ι → V.Point),
      ∀ j, (e ▸ weierstrassBasePoint V F (Q j) : W.Point) = P j := by
  let V : WeierstrassCurve.Affine K :=
    ⟨⟨W.a₁,h1⟩,⟨W.a₂,h2⟩,⟨W.a₃,h3⟩,⟨W.a₄,h4⟩,⟨W.a₆,h6⟩⟩
  have e : V.baseChange F = W := rfl
  refine ⟨V,e,?_⟩
  have lift (R : W.Point) (hr : ∀ b, affineCoords W R b ∈ K) :
      ∃ Q : V.Point, (e ▸ weierstrassBasePoint V F Q : W.Point) = R := by
    cases R with
    | zero => exact ⟨0,rfl⟩
    | some x y hn =>
      let u : K := ⟨x,hr false⟩
      let v : K := ⟨y,hr true⟩
      exact ⟨.some u v ((V.map_nonsingular (algebraMap K F).injective u v).mp hn),rfl⟩
  choose Q hQ using fun i => lift (P i) (hp i)
  exact ⟨Q,hQ⟩

theorem cm_model_support [Fintype ι] (W : WeierstrassCurve.Affine F) (P : ι → W.Point) :
    ∃ s : Finset F, ∀ K : IntermediateField ℚ F, (↑s : Set F) ⊆ K →
      ∃ (V : WeierstrassCurve.Affine K) (e : V.baseChange F = W) (Q : ι → V.Point),
        ∀ j, (e ▸ weierstrassBasePoint V F (Q j) : W.Point) = P j := by
  refine ⟨{W.a₁,W.a₂,W.a₃,W.a₄,W.a₆} ∪
    Finset.univ.image (fun i : ι × Bool => affineCoords W (P i.1) i.2),?_⟩
  intro K h
  apply cm_model_points W P K
  · exact h (Finset.mem_union_left _ (by simp))
  · exact h (Finset.mem_union_left _ (by simp))
  · exact h (Finset.mem_union_left _ (by simp))
  · exact h (Finset.mem_union_left _ (by simp))
  · exact h (Finset.mem_union_left _ (by simp))
  · intro i b
    exact h (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩))

end Q484.Signed
