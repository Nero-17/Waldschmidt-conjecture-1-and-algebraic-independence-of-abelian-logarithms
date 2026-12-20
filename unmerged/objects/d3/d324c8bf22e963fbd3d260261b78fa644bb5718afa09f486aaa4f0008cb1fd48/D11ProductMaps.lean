import Q484.Rank.D11Simple
import Q484.Geometry.MonHom
namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2200000

def d11ProductData (P : AbelianVariety ℚ) : Prop :=
  ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
    IsClosedImmersion i.left →
    ∃ (C W : AbelianVariety ℚ) (k : C.variety ⟶ P.variety)
      (q : W.variety ⟶ B.variety) (t : W.variety ⟶ C.variety)
      (_hk : IsMonHom k) (_hq : IsMonHom q) (_ht : IsMonHom t),
      Nonempty (IsLimit (BinaryFan.mk q t)) ∧
      ∃ (u : P.variety ⟶ W.variety) (_hu : IsMonHom u) (n : ℕ), 0 < n ∧
        ((q ≫ i) * (t ≫ k)) ≫ u = W.multiplication n

theorem d11_product_maps (P : AbelianVariety ℚ) (data : d11ProductData P) :
    d11ComplementMaps P := by
  intro B i hi hcl
  obtain ⟨C,W,k,q,t,hk,hq,ht,⟨h⟩,u,hu,n,hn,hau⟩ := data B i hcl
  let j : B.variety ⟶ W.variety := BinaryFan.IsLimit.lift h (𝟙 B.variety) (1 : B.variety ⟶ C.variety)
  have hjq : j ≫ q = 𝟙 B.variety := BinaryFan.IsLimit.lift_fst h _ _
  have hjt : j ≫ t = 1 := BinaryFan.IsLimit.lift_snd h _ _
  have hj : IsMonHom j := by
    apply isMonHom_of_additive
    intro T x y
    apply BinaryFan.IsLimit.hom_ext h
    · change ((x.toMul * y.toMul) ≫ j) ≫ q =
        ((x.toMul ≫ j) * (y.toMul ≫ j)) ≫ q
      rw [Category.assoc, hjq, Category.comp_id, MonObj.mul_comp]
      simp only [Category.assoc, hjq, Category.comp_id]
    · change ((x.toMul * y.toMul) ≫ j) ≫ t =
        ((x.toMul ≫ j) * (y.toMul ≫ j)) ≫ t
      rw [Category.assoc, hjt, MonObj.comp_one, MonObj.mul_comp]
      simp only [Category.assoc, hjt, MonObj.comp_one, one_mul]
  let a := (q ≫ i) * (t ≫ k)
  have ha : IsMonHom a := by
    apply isMonHom_of_additive
    intro T x y
    change (x.toMul * y.toMul) ≫ a = (x.toMul ≫ a) * (y.toMul ≫ a)
    unfold a
    rw [MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul,
      MonObj.mul_comp, MonObj.mul_comp]
    ac_rfl
  refine ⟨W,j,q,a,u,hj,hq,ha,hu,n,hn,?_,hjq,hau⟩
  unfold a
  rw [MonObj.comp_mul, ← Category.assoc, hjq, Category.id_comp,
    ← Category.assoc, hjt, MonObj.one_comp, mul_one]

theorem d11_product_annihilators (P : AbelianVariety ℚ)
    (desc : d11ClosedDescent P) (data : d11ProductData P)
    (flat : P.MilneFiniteFlat) : rationalAnnihilators P Ω :=
  d11_annihilators P flat (d11_of_addition P
    (d11_closed_addition P desc (d11_product_maps P data)))
#print axioms d11_product_annihilators
end Q484.Rank

