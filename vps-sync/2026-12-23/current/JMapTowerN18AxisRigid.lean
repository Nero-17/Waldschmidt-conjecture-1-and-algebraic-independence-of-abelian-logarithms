import Q484.Height.SchemeFibre
import Q484.Height.RigidFrame
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {B X Y : Over (Spec (.of K))}

private theorem axisComparison (p : X ⟶ B) (π : Y ⟶ B) (a : B ⟶ X) (f : B ⟶ B)
    (h : a ≫ p = f) :
    ∃ e : pullback a (pullback.fst p π) ≅ pullback f π,
      e.hom ≫ pullback.fst f π = pullback.fst a (pullback.fst p π) ∧
      e.hom ≫ pullback.snd f π = pullback.snd a (pullback.fst p π) ≫ pullback.snd p π := by
  subst f
  exact ⟨pullbackRightPullbackFstIso p π a, pullbackRightPullbackFstIso_hom_fst p π a,
    pullbackRightPullbackFstIso_hom_snd p π a⟩

variable [GrpObj B] [GrpObj Y]
theorem n18AxisRigid {I : Type} [LinearOrder I] [Fintype I] (j : PairIndex I)
    (π : Y ⟶ B) [IsMonHom π] (N : ℕ) :
    let p := Pi.π (fun _ : I => B) j.val.1
    let axis : B ⟶ ∏ᶜ fun _ : I => B :=
      Pi.lift (fun i => if i = j.val.1 then 𝟙 B else (1 : B ⟶ B))
    let f := (𝟙 B : B ⟶ B) ^ N
    let a := f ≫ axis
    ∃ e : pullback a (pullback.fst p π) ≅ pullback f π,
      (∀ i, a ≫ Pi.π (fun _ : I => B) i = if i = j.val.1 then f else 1) ∧
      e.hom ≫ pullback.fst f π = pullback.fst a (pullback.fst p π) ∧
      e.hom ≫ pullback.snd f π = pullback.snd a (pullback.fst p π) ≫ pullback.snd p π ∧
      ∀ (T : Over (Spec (.of K))) (z : T ⟶ Y) (hz : z ≫ π = 1),
        ∃! k : T ⟶ pullback a (pullback.fst p π),
          k ≫ pullback.fst _ _ = 1 ∧
          k ≫ pullback.snd _ _ ≫ pullback.snd p π = z ∧
          k ≫ e.hom = pullback.lift (1 : T ⟶ B) z
            (show (1 : T ⟶ B) ≫ f = z ≫ π by
              simp only [f, MonObj.comp_pow, Category.comp_id, one_pow, hz]) ∧
          (Mono z → Mono k) ∧
          (z = 1 → k ≫ e.hom ≫ pullback.snd f π = 1) := by
  intro p axis f a
  have leg (i : I) : a ≫ Pi.π (fun _ : I => B) i = if i = j.val.1 then f else 1 := by
    unfold a axis
    rw [Category.assoc, Pi.lift_comp_π]
    split <;> simp
  have ha : a ≫ p = f := (leg j.val.1).trans (if_pos rfl)
  obtain ⟨e,h₁,h₂⟩ := axisComparison p π a f ha
  refine ⟨e,leg,h₁,h₂,?_⟩
  intro T z hz
  have hf : (1 : T ⟶ B) ≫ f = z ≫ π := by
    simp only [f, MonObj.comp_pow, Category.comp_id, one_pow, hz]
  let t : T ⟶ pullback f π := pullback.lift 1 z hf
  let k := t ≫ e.inv
  have hk : k ≫ e.hom = t := by simp [k]
  have hs : k ≫ pullback.snd a (pullback.fst p π) ≫ pullback.snd p π = z := by
    rw [← h₂, ← Category.assoc, hk]
    exact pullback.lift_snd _ _ _
  refine ⟨k, ⟨?_, hs, hk, ?_, ?_⟩, ?_⟩
  · rw [← h₁, ← Category.assoc, hk]
    exact pullback.lift_fst _ _ _
  · intro hm
    constructor
    intro U u v huv
    apply (cancel_mono z).mp
    rw [← hs, ← Category.assoc, ← Category.assoc, huv]
    simp only [Category.assoc]
  · intro h
    rw [h₂, hs, h]
  · intro k' hk'
    apply (cancel_mono e.hom).mp
    exact hk'.2.2.1.trans hk.symm

#print axioms n18AxisRigid
end
end Q484.Height
