import Q484.Crystal.ExceptionNeroRealizationSourcePoint
import Q484.Signed.GaloisPoint
import Q484.Division.Faithful
import Q484.JointCrystal.CurveTateFinite

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [IsGalois K L] {W : WeierstrassCurve.Affine K}
    (b : CurveBetti W L) (n : ℕ) (hn : n ≠ 0)

include b hn in
theorem sourcePointOpen :
    IsOpen (markedStabilizer K L n (0 : Point (W.baseChange L)) : Set (L ≃ₐ[K] L)) := by
  letI : NeZero n := ⟨hn⟩
  letI : Finite (killedBy n (Point (W.baseChange L))) :=
    Finite.of_injective _ (b.basis n hn).injective
  have he : (markedStabilizer K L n (0 : Point (W.baseChange L)) : Set (L ≃ₐ[K] L)) =
      ⋂ x : killedBy n (Point (W.baseChange L)),
        (MulAction.stabilizer (L ≃ₐ[K] L) x.val : Set (L ≃ₐ[K] L)) := by
    ext g
    rw [Set.mem_iInter]
    change (g ∈ markedStabilizer K L n (0 : Point (W.baseChange L))) ↔ _
    rw [mem_markedStabilizer,smul_zero]
    exact ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x,hx⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun x => Q484.Signed.galoisPointStabilizer W L x.val

include b hn in
theorem sourcePointDegree :
    let H := markedStabilizer K L n (0 : Point (W.baseChange L))
    FiniteDimensional K (IntermediateField.fixedField H) ∧
    Normal K (IntermediateField.fixedField H) ∧
    Module.finrank K (IntermediateField.fixedField H) ≤ n ^ 4 := by
  intro H
  letI : NeZero n := ⟨hn⟩
  have hg : FiniteDimensional K (IntermediateField.fixedField H) ∧
      IsGalois K (IntermediateField.fixedField H) := by
    apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).mp
    rw [show (IntermediateField.fixedField H).fixingSubgroup = H from
      sourcePointClosed (L := L) W n]
    exact ⟨sourcePointOpen b n hn, markedStabilizer_normal (by intro τ; simp)⟩
  letI := hg.1
  letI := hg.2
  refine ⟨hg.1, inferInstance, ?_⟩
  let f := fun g : L ≃ₐ[K] L => (pureColumn n (b.basis n hn) g).toZModLinearMap n
  let code := fun g => (f g (1,0), f g (0,1))
  have enc : ∀ σ τ, code σ = code τ → τ⁻¹ * σ ∈ H := by
    intro σ τ h
    have he (v : ZMod n × ZMod n) : f σ v = f τ v := by
      have formula (g : L ≃ₐ[K] L) :
          f g v = v.1 • f g (1,0) + v.2 • f g (0,1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        apply Prod.ext <;> simp
      rw [formula σ, formula τ, show f σ (1,0) = f τ (1,0) from congrArg Prod.fst h,
        show f σ (0,1) = f τ (0,1) from congrArg Prod.snd h]
    apply mem_markedStabilizer.mpr
    intro x hx
    rw [smul_zero] at hx
    let y : killedBy n (Point (W.baseChange L)) := ⟨x,hx⟩
    have eq := he (b.basis n hn y)
    change b.basis n hn (torsionTranslate n σ ((b.basis n hn).symm (b.basis n hn y))) =
      b.basis n hn (torsionTranslate n τ ((b.basis n hn).symm (b.basis n hn y))) at eq
    rw [AddEquiv.symm_apply_apply] at eq
    rw [mul_smul, inv_smul_eq_iff]
    exact congrArg Subtype.val ((b.basis n hn).injective eq)
  have bound := finrank_le_card_of_fixedField_encoder (IntermediateField.fixedField H)
    H le_rfl code enc
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, show 4 = 2 + 2 by rfl,
    pow_add, sq] using bound

#print axioms sourcePointDegree
end Q484.Crystal.NeroFirstCopy
