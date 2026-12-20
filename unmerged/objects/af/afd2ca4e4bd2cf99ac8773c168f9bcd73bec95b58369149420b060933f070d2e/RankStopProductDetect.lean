import Q484.Rank.AbelianSubgroup
import Q484.HeightFull.RankStopProductBase
import Q484.Rank.ComponentDense
import Q484.Rank.PowerGalois

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank ProductBase
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K : Type} [Field K]

theorem rankStopProductDetect (P : AbelianVariety K) (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun x : P.pointsOver L => m • x))
    (sub : letI := ProductBase.baseTopology P L
      ∀ H : AddSubgroup (P.pointsOver L), IsClosed (H : Set (P.pointsOver L)) →
        IsConnected (H : Set (P.pointsOver L)) →
        (∀ σ : L ≃ₐ[K] L, ∀ y ∈ H, σ • y ∈ H) →
        ∃ (B : AbelianVariety K) (i : B.variety ⟶ P.variety) (_ : IsMonHom i),
          IsClosedImmersion i.left ∧ (mapFieldPoints (L:=L) i).range = H)
    (polar : ∀ (B : AbelianVariety K) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (r : P.variety ⟶ B.variety) (_ : IsMonHom r) (m : ℕ),
        0 < m ∧ i ≫ r = B.multiplication (m:ℤ)) :
    ∀ R : P.points, ¬ DenseRange (fun n : ℤ => pointSupport P.variety (n • R).toMul) →
      ∃ (g : P.pointsOver L →+ P.pointsOver L) (u : P.variety ⟶ P.variety),
        g ≠ 0 ∧ (∀ y, (g y).toMul = y.toMul ≫ u) ∧ g (P.extend L R) = 0 := by
  letI := ProductBase.baseTopology P L
  letI := ProductBase.base_points_noetherian P L
  intro R hnd
  let x := P.extend L R
  let tr := ProductBase.base_translate P L
  let inv := ProductBase.base_neg P L
  let H := pointClosure (AddSubgroup.zmultiples x) tr inv
  let C := componentIn H tr inv
  have hp : C ≠ ⊤ := by
    intro eq
    apply hnd
    apply dense_of_base P L R
    apply (pointClosure_eq_top_iff _ tr inv).mp
    have hle : C ≤ H := by
      rintro y ⟨w,_,rfl⟩
      exact w.property
    exact top_unique (eq ▸ hle)
  have hs : ∀ σ : L ≃ₐ[K] L, ∀ y ∈ C, σ • y ∈ C := by
    intro σ
    let u : P.pointsOver L ≃+ P.pointsOver L :=
      { toFun := fun y => σ • y
        invFun := fun y => σ⁻¹ • y
        left_inv := fun y => inv_smul_smul σ y
        right_inv := fun y => smul_inv_smul σ y
        map_add' := fun y w => smul_add σ y w }
    exact component_zmultiples_stable tr inv x u (ProductBase.base_galois_continuous P L σ)
      (smul_extendPoints (E := P.variety) σ R)
  obtain ⟨hcl,hconn⟩ := closed_connected_component (AddSubgroup.zmultiples x) tr inv
  obtain ⟨B,i,hi,hclosed,hrange⟩ := sub C hcl hconn hs
  obtain ⟨r,hr,m,hm,he⟩ := polar B i hclosed
  have hsub : C.subtype.range = C := by ext y; simp
  obtain ⟨a,y,ha,hy,_⟩ := component_dense_multiple tr inv x C.subtype Subtype.val_injective
    hcl.isClosedEmbedding_subtypeVal.isClosedMap hsub
  let f := mapFieldPoints (L:=L) i
  let q := mapFieldPoints (L:=L) r
  let g : P.pointsOver L →+ P.pointsOver L := m • AddMonoidHom.id _ - f.comp q
  have eval (z : P.pointsOver L) : g z = m • z - f (q z) := by simp [g]
  have nonzero : g ≠ 0 := by
    intro hg
    apply hp
    rw [← hrange]
    apply top_unique
    intro z _
    obtain ⟨w,rfl⟩ := div m hm z
    refine ⟨q w,?_⟩
    exact (sub_eq_zero.mp ((eval w).symm.trans (by rw [hg]; rfl))).symm
  refine ⟨a • g, P.multiplication (a:ℤ) ≫ (P.multiplication (m:ℤ) * (r ≫ i)⁻¹),?_,?_,?_⟩
  · intro hz
    apply nonzero
    apply AddMonoidHom.ext
    intro z
    obtain ⟨w,rfl⟩ := div a ha z
    change g (a • w) = 0
    rw [map_nsmul]
    exact DFunLike.congr_fun hz w
  · intro z
    rw [← Category.assoc, P.multiplication_apply, natCast_zsmul, MonObj.comp_mul,
      P.multiplication_apply, natCast_zsmul, GrpObj.comp_inv, ← Category.assoc]
    rw [AddMonoidHom.smul_apply, ← map_nsmul,eval,sub_eq_add_neg]
    rfl
  · change a • g x = 0
    rw [← map_nsmul,← hy]
    have hy' : C.subtype y ∈ f.range := by rw [show f.range = C from hrange]; exact y.property
    obtain ⟨z,hz⟩ := hy'
    have hq : q (f z) = m • z := by
      apply Additive.toMul.injective
      change (z.toMul ≫ i) ≫ r = _
      rw [Category.assoc,he,B.multiplication_apply,natCast_zsmul]
    rw [← hz,eval,hq,map_nsmul,sub_self]

#print axioms rankStopProductDetect
end Q484.HeightFull


