import Q484.Rank.D11DescendGroup23
import Q484.Rank.D11GroupFiber23
namespace Q484.Rank
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem d11_descend_fiber23 (A : AbelianVariety ℚ) :
    letI := baseTopology A Ω
    ∀ H : AddSubgroup (A.pointsOver Ω), IsClosed (H : Set (A.pointsOver Ω)) →
    IsConnected (H : Set (A.pointsOver Ω)) →
    (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) →
    ∃ (X : Over (Spec (.of ℚ))) (i : X ⟶ A.variety)
      (_ : GrpObj X) (_ : IsCommMonObj X) (_ : IsMonHom i),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced X.left ∧
      LocallyOfFiniteType X.hom ∧ Flat X.hom ∧ IsProper X.hom ∧
      ConnectedSpace ↥(pullback X.hom (fieldSpecMap ℚ Ω) : Scheme) ∧
      (mapFieldPoints (L := Ω) i).range = H := by
  letI := baseTopology A Ω
  intro H hc hk hg
  obtain ⟨X,i,hi,hr,hkX,h,ht,hf,_⟩ := d11_descend_group23 A H hc hk hg
  obtain ⟨gx,cx,mi⟩ := d11GroupFiber23 A i H h
  have hp : IsProper X.hom := by rw [← Over.w i]; infer_instance
  refine ⟨X,i,gx,cx,mi,hi,hr,ht,hf,hp,hkX,?_⟩
  apply AddSubgroup.ext
  intro x
  rw [h x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.toMul,rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨Additive.ofMul y,Additive.toMul.injective hy⟩

theorem d11_descend_smooth23 (A : AbelianVariety ℚ)
    (hsmooth : ∀ X : Over (Spec (.of ℚ)), ∀ [GrpObj X] [IsCommMonObj X],
      AlgebraicGeometry.IsReduced X.left → LocallyOfFiniteType X.hom →
      Flat X.hom → IsProper X.hom →
      ConnectedSpace ↥(pullback X.hom (fieldSpecMap ℚ Ω) : Scheme) → Smooth X.hom) :
    d11ClosedDescent A := by
  letI := baseTopology A Ω
  intro H hc hk hg _
  obtain ⟨X,i,gx,cx,mi,hi,hr,ht,hf,hp,hkX,h⟩ := d11_descend_fiber23 A H hc hk hg
  letI : GrpObj X := gx
  letI : IsCommMonObj X := cx
  letI : Smooth X.hom := hsmooth X hr ht hf hp hkX
  letI : IsProper X.hom := hp
  let B := AbelianVariety.mk X hkX
  letI : Smooth X.hom := hsmooth X hr ht hf hp hkX
  letI : IsProper X.hom := hp
  let B : AbelianVariety ℚ := { variety := X, connected := hkX }
  exact ⟨B,i,mi,hi,h⟩

#print axioms d11_descend_fiber23
#print axioms d11_descend_smooth23
end Q484.Rank
