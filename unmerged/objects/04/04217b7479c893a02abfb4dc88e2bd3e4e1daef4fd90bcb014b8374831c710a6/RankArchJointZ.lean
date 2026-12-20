import Q484.HeightComplex.SchemeJointProject
import Q484.Division.Lift
import Q484.AddSection.Vector
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Division
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2200000
variable {L F I : Type} [Field L] [Field F] [Algebra L F] [CharZero F] [Fintype I]
    {A : AbelianVariety L} (E : VectorExtension A)
    {G G₀ : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety))
    [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) i)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)]
    {N : ℕ} [NeZero N]
local instance : IsMonHom E.projection := isMonHom_of_additive E.projection E.additive
local notation "X" => Over.mk (fieldSpecMap L F)

theorem rankArchVectorZ (a : E.ambientPoints F) (b : A.pointsOver F)
    (h : N • b = E.project _ a) :
    ∃ c : E.ambientPoints F, N • c = a ∧ E.project _ c = b := by
  obtain ⟨y,hy⟩ := schemeJointProject E b
  change E.project _ y = b at hy
  have hk : a - N • y ∈ (E.project X).ker := by
    rw [AddMonoidHom.mem_ker,map_sub,map_nsmul,hy,h,sub_self]
  obtain ⟨v,hv⟩ := E.project_ker_le_ambientKernel F hk
  let w := fun i => v i / (N : F)
  have hw : N • w = v := by
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have he : E.project _ (E.ambientKernel F w) = 0 :=
    (E.exactness _ _).mpr ⟨fun k => (Scheme.ΓSpecIso (.of F)).inv (w k),rfl⟩
  exact ⟨E.ambientKernel F w + y,by rw [smul_add,← map_nsmul,hw,hv,sub_add_cancel],
    by rw [map_add,he,zero_add,hy]⟩

include joint in
theorem rankArchJointZ (x : schemePoints G X) (y : schemePoints G₀ X)
    (h : N • y = mapFieldPoints r₀ x) :
    ∃! z, N • z = x ∧ mapFieldPoints r₀ z = y := by
  let p := fun i => mapFieldPoints (L:=F) (vE ≫ Pi.π (fun _ : I => E.total) i)
  let b := fun i => mapFieldPoints (L:=F) (u₀ ≫ Pi.π (fun _ : I => A.variety) i)
  have proj (a : schemePoints G X) (i : I) : b i (mapFieldPoints r₀ a) = E.project _ (p i a) := by
    apply Additive.toMul.injective
    change (a.toMul ≫ r₀) ≫ u₀ ≫ Pi.π _ i = (a.toMul ≫ vE ≫ Pi.π _ i) ≫ E.projection
    rw [Category.assoc,← Category.assoc r₀ u₀,joint.w]
    simp only [Category.assoc,Pi.lift_comp_π]
  choose c hc he using fun i => rankArchVectorZ E (N:=N) (p i x) (b i y)
    (by rw [← map_nsmul,h,proj])
  let t := Pi.lift (fun i => (c i).toMul)
  have ht : y.toMul ≫ u₀ = t ≫ Pi.lift (fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection) := by
    apply Pi.hom_ext
    intro i
    simp only [t,Category.assoc,Pi.lift_comp_π,Pi.lift_comp_π_assoc]
    exact congrArg Additive.toMul (he i).symm
  let z : schemePoints G X := Additive.ofMul (joint.lift y.toMul t ht)
  have hr : mapFieldPoints r₀ z = y := congrArg Additive.ofMul (joint.lift_fst _ _ ht)
  have hz (i) : p i z = c i := by
    apply Additive.toMul.injective
    change joint.lift y.toMul t ht ≫ vE ≫ Pi.π _ i = _
    rw [← Category.assoc,joint.lift_snd]
    exact Pi.lift_comp_π _ _
  have ext (a d : schemePoints G X) (h₁ : mapFieldPoints r₀ a = mapFieldPoints r₀ d)
      (h₂ : ∀ i, p i a = p i d) : a = d := by
    apply Additive.toMul.injective
    apply joint.hom_ext (congrArg Additive.toMul h₁)
    apply Pi.hom_ext
    intro i
    rw [Category.assoc,Category.assoc]
    exact congrArg Additive.toMul (h₂ i)
  refine ⟨z,⟨ext _ _ (by rw [map_nsmul,hr,h]) (fun i => by rw [map_nsmul,hz,hc]),hr⟩,?_⟩
  intro a ha
  apply ext _ _ (ha.2.trans hr.symm)
  intro i
  apply project_division_injective E (fieldSpecMap L F) (NeZero.pos N)
  · rw [← map_nsmul,ha.1,hz,hc]
  · rw [← proj,ha.2,hz,he]

#print axioms rankArchJointZ
end Q484.Height
