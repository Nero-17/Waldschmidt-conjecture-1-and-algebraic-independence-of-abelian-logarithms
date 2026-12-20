import Q484.HeightFull.RankStopProductBase
import Mathlib

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry ProductBase
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [IsGalois L K] [IsAlgClosed K] [CharZero K]

/-- Geometric inputs. The first is the support conclusion of Milne, Algebraic
Groups 1.45 (corrected). The second combines AG 16.8–9 applied to the
subvariety and its group operations, smoothness of reduced groups over a
perfect field, and identification of algebraic closures over L. -/
structure ActionSubReferences : Prop where
  reduced : ∀ (B : AbelianVariety L) (H : AddSubgroup (B.pointsOver K)),
    letI := baseTopology B K
    IsClosed (H : Set (B.pointsOver K)) →
    ∃ (Z : Scheme) (j : Z ⟶ pullback B.variety.hom (fieldSpecMap L K)),
      IsClosedImmersion j ∧ IsReduced Z ∧
      Set.range j = closure (baseSupport B K '' (H : Set (B.pointsOver K)))
  descend : (∀ x : K, (∀ σ : K ≃ₐ[L] K, σ x = x) → ∃ z : L, algebraMap L K z = x) →
    ∀ (B : AbelianVariety L) (Z : Scheme) (j : Z ⟶ pullback B.variety.hom (fieldSpecMap L K)),
    IsClosedImmersion j → IsReduced Z →
    let S := baseSupport B K ⁻¹' Set.range j
    (0 : B.pointsOver K) ∈ S → (∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) →
    (∀ σ : K ≃ₐ[L] K, ∀ y, σ • y ∈ S ↔ y ∈ S) →
    ∃ (Y : Over (Spec (.of L))) (_ : GrpObj Y) (_ : IsCommMonObj Y)
      (i : Y ⟶ B.variety) (_ : IsMonHom i),
      IsClosedImmersion i.left ∧ Smooth Y.hom ∧
      Nonempty (↥(pullback Y.hom (fieldSpecMap L (AlgebraicClosure L)) : Scheme) ≃ₜ
        ↥(Set.range j)) ∧
      ((mapFieldPoints (L:=K) i).range : Set (B.pointsOver K)) = S

variable {L K}
theorem actionSubDescent (refs : ActionSubReferences L K) :
    ∀ B : AbelianVariety L, letI := ProductBase.baseTopology B K
      ∀ H : AddSubgroup (B.pointsOver K), IsClosed (H : Set (B.pointsOver K)) →
        _root_.IsConnected (H : Set (B.pointsOver K)) →
        (∀ σ : K ≃ₐ[L] K, ∀ y ∈ H, σ • y ∈ H) →
        ∃ (C : AbelianVariety L) (i : C.variety ⟶ B.variety) (_ : IsMonHom i),
          IsClosedImmersion i.left ∧ (mapFieldPoints (L:=K) i).range = H := by
  intro B
  letI := baseTopology B K
  intro H hc hn hs
  have hi : Topology.IsInducing (baseSupport B K) := ⟨rfl⟩
  obtain ⟨Z,j,hj,hr,hZ⟩ := refs.reduced B H hc
  have hS : baseSupport B K ⁻¹' Set.range j = (H : Set (B.pointsOver K)) := by
    rw [hZ, ← hi.closure_eq_preimage_closure_image, hc.closure_eq]
  have conn : _root_.IsConnected (Set.range j) := by
    rw [hZ]
    exact (hn.image _ hi.continuous.continuousOn).closure
  have fixed (x : K) (h : ∀ σ : K ≃ₐ[L] K, σ x = x) : ∃ z : L, algebraMap L K z = x := by
    apply IntermediateField.mem_bot.mp
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField L K),
      IntermediateField.mem_fixedField_iff]
    exact fun g _ => h g
  have d := refs.descend fixed B Z j hj hr
  dsimp only at d
  rw [hS] at d
  have stable (σ : K ≃ₐ[L] K) (y : B.pointsOver K) : σ • y ∈ H ↔ y ∈ H :=
    ⟨fun h => by simpa only [inv_smul_smul] using hs σ⁻¹ _ h, hs σ y⟩
  obtain ⟨Y,g,c,i,m,hi',sm,⟨e⟩,he⟩ := d H.zero_mem (fun _ hx _ hy => H.sub_mem hx hy) stable
  haveI : IsProper Y.hom := by
    rw [← Over.w i]
    infer_instance
  haveI : ConnectedSpace (Set.range j) := isConnected_iff_connectedSpace.mp conn
  let C : AbelianVariety L := { variety := Y, connected := e.symm.surjective.connectedSpace e.symm.continuous }
  exact ⟨C,i,m,hi',SetLike.coe_injective he⟩

#print axioms actionSubDescent
end Q484.HeightFull
