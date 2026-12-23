import Q484.HeightFull.ActionPureCM
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj ComplexConjugate
namespace Q484.Height
noncomputable section
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [Algebra K ℂ] (B : AbelianVariety K)
local notation "E" => B.pointsOver ℂ

def n18Geometric (f : E →+ E) : Prop :=
  ∃ u : B.variety ⟶ B.variety, ∀ y : E, (f y).toMul = y.toMul ≫ u

/-- The analytic inputs to be filled are the normalized period uniformization,
the lift of geometric maps to the universal cover and the real structure. -/
theorem n18EndOrderBasis (p : ℂ →+ E) (onto : Function.Surjective p)
    (τ : ℂ) (nonreal : τ ≠ conj τ)
    (period : ∀ z, p z = 0 ↔ ∃ a b : ℤ, z = a + b * τ)
    (lifts : ∀ f, n18Geometric B f → ∃ c : ℂ, ∀ z, f (p z) = p (c*z))
    (J : E →+ E) (w : ℂ) (realStructure : ∀ z, J (p z) = p (w * conj z)) :
    (∀ f, n18Geometric B f → ∃ n : ℤ, ∀ y, f y = n • y) ∨
    ∃ (θ : E →+ E) (t d : ℤ), n18Geometric B θ ∧ t^2 - 4*d ≠ 0 ∧
      (∀ y, θ (θ y) = t • θ y - d • y) ∧
      (∀ y, J (θ y) = t • J y - θ (J y)) ∧
      ∀ f, n18Geometric B f → ∃ a b : ℤ, ∀ y, f y = a • y + b • θ y := by
  have unit : p 1 = 0 := (period _).mpr ⟨1,0,by simp⟩
  have tau : p τ = 0 := (period _).mpr ⟨0,1,by simp⟩
  let H : AddSubgroup ℤ :=
    { carrier := {b | ∃ (a : ℤ) (f : E →+ E), n18Geometric B f ∧
        ∀ z : ℂ, f (p z) = p (((a : ℂ) + b * τ)*z)}
      zero_mem' := by
        refine ⟨0, 0, ⟨1, fun y => ?_⟩, fun z => by simp⟩
        exact (MonObj.comp_one (M := B.variety) y.toMul).symm
      add_mem' := by
        rintro b c ⟨a,f,⟨u,hu⟩,hf⟩ ⟨d,g,⟨v,hv⟩,hg⟩
        refine ⟨a+d,f+g,⟨u*v,fun y => ?_⟩,fun z => ?_⟩
        · change (f y).toMul * (g y).toMul = _
          rw [hu,hv,MonObj.comp_mul]
        · rw [AddMonoidHom.add_apply,hf,hg,← map_add]
          congr 1
          push_cast
          ring
      neg_mem' := by
        rintro b ⟨a,f,⟨u,hu⟩,hf⟩
        refine ⟨-a,-f,⟨u⁻¹,fun y => ?_⟩,fun z => ?_⟩
        · change (f y).toMul⁻¹ = _
          rw [hu,GrpObj.comp_inv]
        · rw [AddMonoidHom.neg_apply,hf,← map_neg]
          congr 1
          push_cast
          ring }
  obtain ⟨m,hm⟩ := IsAddCyclic.exists_generator (α := H)
  obtain ⟨a,θ,hθ,act⟩ := m.property
  let c : ℂ := (a : ℂ) + (m.val : ℂ)*τ
  have expand (f : E →+ E) (hf : n18Geometric B f) :
      ∃ x b : ℤ, ∀ y, f y = x • y + b • θ y := by
    obtain ⟨v,hv⟩ := lifts f hf
    obtain ⟨x,b,eq⟩ := (period v).mp (by simpa [unit] using (hv 1).symm)
    subst v
    have hb : b ∈ H := ⟨x,f,hf,hv⟩
    obtain ⟨n,hn⟩ := hm ⟨b,hb⟩
    have nb : n * m.val = b := by
      simpa using congrArg (fun i : H => (i : ℤ)) hn
    refine ⟨x-n*a,n,fun y => ?_⟩
    obtain ⟨z,rfl⟩ := onto y
    rw [hv,act,← map_zsmul,← map_zsmul,← map_add,← nb]
    congr 1
    simp only [zsmul_eq_mul]
    push_cast
    ring
  by_cases h : m.val = 0
  · left
    intro f hf
    obtain ⟨x,b,hb⟩ := expand f hf
    refine ⟨x+b*a,fun y => ?_⟩
    obtain ⟨z,rfl⟩ := onto y
    have ha : θ (p z) = a • p z := by
      rw [act,← map_zsmul]
      simp [h,zsmul_eq_mul]
    rw [hb,ha,add_smul,mul_smul]
  right
  have nc : c ≠ conj c := by
    simp only [c,map_add,map_mul,map_intCast]
    exact fun he => nonreal (mul_left_cancel₀ (by exact_mod_cast h : (m.val : ℂ) ≠ 0)
      (add_left_cancel he))
  obtain ⟨u,v,huv⟩ := (period (c*τ)).mp (by
    change p (((a : ℂ) + (m.val : ℂ)*τ)*τ) = 0
    rw [← act,tau,map_zero])
  let t := a+v
  let d := a*v-m.val*u
  have poly : c*c = (t : ℂ)*c - d := by
    unfold t d
    push_cast
    unfold c at huv ⊢
    linear_combination (m.val : ℂ) * huv
  have cp := congrArg (fun z : ℂ => conj z) poly
  simp only [map_mul,map_sub,map_intCast] at cp
  have tr : conj c = (t : ℂ) - c := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr nc)
    rw [mul_zero]
    linear_combination poly - cp
  have disc : t^2 - 4*d ≠ 0 := by
    intro he
    have he' : (t : ℂ)^2 - 4*(d : ℂ) = 0 := by exact_mod_cast he
    apply nc
    rw [tr]
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination 4*poly + he'
  refine ⟨θ,t,d,hθ,disc,?_,?_,expand⟩
  · intro y
    obtain ⟨z,rfl⟩ := onto y
    rw [act]
    rw [act,← map_zsmul,← map_zsmul,← map_sub]
    congr 1
    change c*(c*z) = t • (c*z) - d • z
    rw [← mul_assoc,poly]
    simp only [zsmul_eq_mul]
    ring
  · intro y
    obtain ⟨z,rfl⟩ := onto y
    rw [act,realStructure,realStructure,act,← map_zsmul,← map_sub]
    congr 1
    change w * conj (c*z) = t • (w * conj z) - c * (w * conj z)
    rw [map_mul,tr,zsmul_eq_mul]
    ring
end
end Q484.Height
