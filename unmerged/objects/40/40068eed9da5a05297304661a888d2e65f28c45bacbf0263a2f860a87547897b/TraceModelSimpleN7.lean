import Q484.Curve.PolarSubgroup
import Q484.Curve.FieldEndDivision
import Q484.Rank.BaseSimple

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
attribute [local instance] schemePointZariski pointZariski

def traceIsoN7 (A : AbelianVariety ℚ) :
    (powerBaseObject A).variety ≅ ambientBase A.variety Ω := Iso.refl _

instance traceIsoN7_hom (A : AbelianVariety ℚ) : IsMonHom (traceIsoN7 A).hom := by
  change IsMonHom (𝟙 (ambientBase A.variety Ω))
  infer_instance

instance traceIsoN7_inv (A : AbelianVariety ℚ) : IsMonHom (traceIsoN7 A).inv := by
  change IsMonHom (𝟙 (ambientBase A.variety Ω))
  infer_instance

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
theorem traceModelSimpleN7 (A : AbelianVariety ℚ) (simple : simpleOnGeometricSubgroups A Ω) :
    modelSimple (powerBaseObject A) A (traceIsoN7 A) := by
  letI := baseTopology A Ω
  letI := modelAction (powerBaseObject A) A (traceIsoN7 A)
  intro H hc hk hgal
  let e : A.pointsOver Ω ≃+ (powerBaseObject A).points := extendedPoints A
  have hi : Topology.IsInducing e := by
    let t : (powerBaseObject A).points → (powerBaseObject A).variety.left :=
      fun y => pointSupport (powerBaseObject A).variety y.toMul
    constructor
    change _ = TopologicalSpace.induced e (TopologicalSpace.induced t _)
    rw [induced_compose] <;> rfl
  have inv : Continuous e.symm := hi.continuous_iff.mpr (by
    change Continuous (fun x => e (e.symm x))
    simp only [AddEquiv.apply_symm_apply]
    exact continuous_id)
  let D := H.comap e.toAddMonoidHom
  have dc : IsClosed (D : Set (A.pointsOver Ω)) := hc.preimage hi.continuous
  have dk : IsConnected (D : Set (A.pointsOver Ω)) := by
    have eq : (D : Set (A.pointsOver Ω)) = e.symm '' (H : Set (powerBaseObject A).points) := by
      ext x
      change e x ∈ H ↔ ∃ y ∈ H, e.symm y = x
      constructor
      · exact fun h => ⟨e x,h,e.symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        rwa [e.apply_symm_apply]
    rw [eq]
    exact hk.image e.symm inv.continuousOn
  have eq (x : (powerBaseObject A).points) :
      modelPointEquiv (powerBaseObject A) A (traceIsoN7 A) x = e.symm x := by
    change Additive.ofMul (ambientForgetPoint (x.toMul ≫ 𝟙 _)) =
      Additive.ofMul (ambientForgetPoint x.toMul)
    rw [Category.comp_id]
  have stable (σ : Ω ≃ₐ[ℚ] Ω) (y : A.pointsOver Ω) (hy : y ∈ D) : σ • y ∈ D := by
    have equiv := modelPointEquiv_smul (powerBaseObject A) A (traceIsoN7 A) σ (e y)
    change modelPointEquiv (powerBaseObject A) A (traceIsoN7 A) (σ • e y) =
      σ • modelPointEquiv (powerBaseObject A) A (traceIsoN7 A) (e y) at equiv
    rw [eq,eq,e.symm_apply_apply] at equiv
    change e (σ • y) ∈ H
    rw [← equiv,e.apply_symm_apply]
    exact hgal σ (e y) hy
  rcases simple D dc dk stable with bot | top
  · left
    apply bot_unique
    intro x hx
    have mem : e.symm x ∈ D := by
      change e (e.symm x) ∈ H
      rwa [e.apply_symm_apply]
    rw [bot,AddSubgroup.mem_bot] at mem
    exact AddSubgroup.mem_bot.mpr (e.symm.injective (mem.trans (map_zero e.symm).symm))
  · right
    apply top_unique
    intro x _
    have mem : e.symm x ∈ D := by rw [top]; trivial
    change e (e.symm x) ∈ H at mem
    rwa [e.apply_symm_apply] at mem

#print axioms traceModelSimpleN7
end
end Q484.Curve
