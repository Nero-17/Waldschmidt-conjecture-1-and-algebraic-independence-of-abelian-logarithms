import Q484.JointCrystal.ManyRealCostInjective
import Q484.JointCrystal.ManyRealCostGood
namespace Q484.JointCrystal
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Division IntermediateField
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]

theorem many_real_cost_fixed {O k : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Algebra O L] [IsFractionRing O L] [Field k]
    (r : O →+* k) (W : WeierstrassCurve O) [(W.map r).IsElliptic]
    (N : ℕ) (integral : ∀ P : (W.map (algebraMap O L)).toAffine.Point, P ≠ 0 → N • P = 0 →
      ∃ a : O, algebraMap O L a = affineCoords _ P false)
    (E : WeierstrassCurve.Affine K)
    (he : E.baseChange L = (W.map (algebraMap O L)).toAffine)
    (g : L ≃ₐ[K] L)
    (inertia : ∀ a b : O, g (algebraMap O L a) = algebraMap O L b → r a = r b)
    (P : (E.baseChange L).Point) (ht : N • P = 0) : g • P = P := by
  have inj : ∀ (C : WeierstrassCurve.Affine L), C = (W.map (algebraMap O L)).toAffine →
      ∀ P Q : C.Point, P ≠ 0 → Q ≠ 0 → N • P = 0 → N • Q = 0 →
      (∀ b, g (affineCoords _ P b) = affineCoords _ Q b) → P = Q := by
    rintro _ rfl P Q hp hq h₁ h₂ hc
    apply many_real_cost_injective r W N integral P Q hp hq h₁ h₂
    intro b a c ha hc'
    apply inertia
    rw [ha,hc',hc]
  by_cases h : P = 0
  · rw [h,smul_zero]
  symm
  apply inj _ he P (g • P) h (fun e => h (by simpa only [inv_smul_smul,smul_zero] using congrArg (fun Q => g⁻¹ • Q) e)) ht
  · rw [smul_comm,ht,smul_zero]
  intro b
  cases P with
  | zero => exact (h rfl).elim
  | some x y p => cases b <;> rfl

theorem many_real_cost_descend [IsGalois K L] (E : WeierstrassCurve.Affine K)
    (N : ℕ) (F : IntermediateField K L) [DecidableEq F]
    (he : F = IntermediateField.fixedField (markedStabilizer K L N (0 : (E.baseChange L).Point)))
    (g : F ≃ₐ[K] F) (fix : ∀ P : (E.baseChange F).Point, N • P = 0 → g • P = P) :
    ∀ z : F, g z = z := by
  intro z
  apply (algebraMap F L).injective
  rw [← AlgEquiv.liftNormal_commutes]
  apply (mem_fixedField_iff _ _).mp (show (z : L) ∈ IntermediateField.fixedField
    (markedStabilizer K L N (0 : (E.baseChange L).Point)) from he ▸ z.property)
  apply mem_markedStabilizer.mpr
  intro P hp
  rw [smul_zero] at hp
  cases P with
  | zero => exact smul_zero _
  | some x y h =>
    have mem : x ∈ F ∧ y ∈ F := by
      rw [he,mem_fixedField_iff,mem_fixedField_iff]
      have e (τ : L ≃ₐ[K] L) (hτ : τ ∈ markedStabilizer K L N (0 : (E.baseChange L).Point)) :
          τ x = x ∧ τ y = y := by
        have eq := mem_markedStabilizer.mp hτ (Point.some _ _ h) (by rw [smul_zero]; exact hp)
        exact Point.some.inj eq
      exact ⟨fun τ ht => (e τ ht).1,fun τ ht => (e τ ht).2⟩
    let a : F := ⟨x,mem.1⟩
    let b : F := ⟨y,mem.2⟩
    let f := IsScalarTower.toAlgHom K F L
    have h' := (E.baseChange_nonsingular f.injective a b).mp h
    have ht : N • Point.some a b h' = 0 := by
      apply Point.map_injective (W' := E) f
      rw [map_nsmul,map_zero]
      exact hp
    have eq : g a = a ∧ g b = b := Point.some.inj (fix _ ht)
    change Point.map (W' := E) (g.liftNormal L).toAlgHom (Point.some x y h) = _
    rw [Point.map_some,Point.some.injEq]
    exact ⟨(g.liftNormal_commutes L a).trans (congrArg (algebraMap F L) eq.1),
      (g.liftNormal_commutes L b).trans (congrArg (algebraMap F L) eq.2)⟩
end Q484.JointCrystal

