import Q484.HeightFull.VectorOpenLocalization

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace ActualVectorAtlas
variable {R : Type} [CommRing R]

/-- On the overlap the affine zero section has infinity coordinate d. -/
def Fiber (d : R) := {p : R × R // p.2 = p.1 + d}

def affine (d : R) : R ≃ Fiber d where
  toFun x := ⟨(x,x+d),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.symm)

def infinity (d : R) : R ≃ Fiber d where
  toFun y := ⟨(y-d,y), (sub_add_cancel y d).symm⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext (sub_eq_iff_eq_add.mpr p.property) rfl)

def shift {d : R} (z : R) (p : Fiber d) : Fiber d :=
  ⟨(p.val.1 + z,p.val.2 + z), by
    change p.val.2 + z = p.val.1 + z + d
    rw [p.property,add_right_comm]⟩

theorem simpleTransitive {d : R} (p q : Fiber d) :
    ∃! z : R, shift z p = q := by
  refine ⟨q.val.1 - p.val.1, ?_, ?_⟩
  · apply (affine d).symm.injective
    change p.val.1 + (q.val.1 - p.val.1) = q.val.1
    abel
  · intro z h
    have e : p.val.1 + z = q.val.1 := congrArg (fun t : Fiber d => t.val.1) h
    rw [← e]
    abel

theorem overlap {K : Type} [Field K] (A : AbelianVariety K)
    (U V : A.variety.left.Opens) (hv : IsAffineOpen V)
    (s : Γ((vectorOpen A V).left,⊤)) (basic : V.toScheme.basicOpen s = V.ι ⁻¹ᵁ U) :
    let W := (vectorOpen A (U ⊓ V)).left
    let b := (vectorOpenLE A (inf_le_right (a := U) (b := V))).left
    ∃ d : Γ(W,⊤), d * b.appTop s = 1 ∧
      (∀ (T : Scheme.{0}) (f : T ⟶ W),
        (∀ x : Γ(T,⊤), (infinity (f.appTop d)).symm (affine (f.appTop d) x) =
          x + f.appTop d) ∧
        (∀ p q : Fiber (f.appTop d), ∃! z : Γ(T,⊤), shift z p = q) ∧
        f.appTop d * f.appTop (b.appTop s) = 1) := by
  intro W b
  letI := b.appTop.hom.toAlgebra
  haveI := vectorOpenLocalization A U V hv s basic
  have hu : IsUnit (b.appTop s) :=
    IsLocalization.map_units Γ(W,⊤) (⟨s,1,pow_one s⟩ : Submonoid.powers s)
  obtain ⟨u,hu⟩ := hu
  have hd : (↑(u⁻¹) : Γ(W,⊤)) * b.appTop s = 1 := by
    rw [← hu]
    exact u.inv_mul
  refine ⟨_,hd,?_⟩
  intro T f
  exact ⟨fun _ => rfl, fun p q => simpleTransitive p q, by rw [← map_mul,hd,map_one]⟩

#print axioms overlap
end ActualVectorAtlas
end Q484.HeightFull
