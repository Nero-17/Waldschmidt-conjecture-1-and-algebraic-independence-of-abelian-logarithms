import ABN48Projection

namespace Q484.Curve
noncomputable section
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]
  [DecidableEq DescentField] [DecidableEq ℚ_[2]]
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

private theorem n48LowerTrace (lt : L →+ C) (li : C →+ L) (σ : L →+ L)
    (sum : ∀ y, y + σ y + σ (σ y) + σ (σ (σ y)) + σ (σ (σ (σ y))) = li (lt y))
    (act : UnitClasses F →ₗ[ZMod 2] UnitClasses F)
    (u : ModTwo L →ₗ[ZMod 2] UnitClasses F)
    (eqv : ∀ y, u (onModTwo σ y) = act (u y)) (y : ModTwo L) :
    normFive act (u y) = u (onModTwo li (onModTwo lt y)) := by
  let s := onModTwo σ
  have h : y + s y + s (s y) + s (s (s y)) + s (s (s (s y))) =
      onModTwo li (onModTwo lt y) := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg (fun w : L => (QuotientAddGroup.mk w : ModTwo L)) (sum z)
  rw [← h]
  simp only [s, normFive, map_add, eqv, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply]

theorem n48Lower (ι : DescentField →+* F) (σ : F →+* F)
    (distinct : Function.Injective (fun i : Fin 5 => σ^[i.val] (ι descentTheta)))
    {O R k : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Algebra O F] [IsFractionRing O F] [CommRing R] [Field k] [Fintype k]
    (q : O →+* R) (ρ : R →+* k) (card : Fintype.card k = 32)
    (surj : Function.Surjective q)
    (four : ∀ x, q x = 0 ↔ (4 : O) ∣ x)
    (two : ∀ x, ρ (q x) = 0 ↔ (2 : O) ∣ x)
    (nz : (2 : O) ≠ 0) (t : O) (ht : t^5 = t^3 + 1)
    (e : ι descentTheta = algebraMap O F t)
    (lt : L →+ C) (li : C →+ L) (ldeg : ∀ x, lt (li x) = 5 • x)
    (sum : ∀ y, let a := descentPointMap σ
                y + a y + a (a y) + a (a (a y)) + a (a (a (a y))) = li (lt y)) 
    (incl : WeierstrassCurve.Affine.Point (descentCurve ℚ) →+
      WeierstrassCurve.Affine.Point (descentCurve DescentField))
    (base : WeierstrassCurve.Affine.Point (descentCurve ℚ) →+ C)
    (res : ∀ z, descentPointMap ι (incl z) = li (base z)) :
    let loc := onModTwo (descentPointMap ι)
    let P := loc (QuotientAddGroup.mk ellipticSecond)
    P ∈ LinearMap.ker (onModTwo lt) ∧ kummerFirstModTwo F P ≠ 0 ∧
    (∀ x, onModTwo lt (loc (concretePair x)) = 0) ∧
    Function.Injective ((kummerFirstModTwo F).comp (loc.comp concretePair)) ∧
    (∀ x, concretePair x ∈ LinearMap.range (onModTwo incl) → x = 0) := by
  intro loc P
  have proj := n48Projection ι σ distinct q ρ card surj four two nz t ht e lt li ldeg sum
  have h₁ := n48LowerTrace lt li (descentPointMap σ) sum (unitClassMap σ)
    (kummerFirstModTwo F) (kummerFirst_natural σ)
  have h₂ := n48LowerTrace lt li (descentPointMap σ) sum (unitClassMap σ)
    (kummerSecondModTwo F) (kummerSecond_natural σ)
  have vanish (x : ZMod 2 × ZMod 2) : onModTwo lt (onModTwo (descentPointMap ι) (concretePair x)) = 0 := by
    have h : onModTwo li (onModTwo lt (onModTwo (descentPointMap ι) (concretePair x))) = 0 := by
      apply kummerJointInjective F
      rw [map_zero]
      apply Prod.ext
      · change kummerFirstModTwo F _ = 0
        rw [← h₁, kummerFirst_natural ι, classNormFive ι σ distinct,
          (concretePair_norm x).1, map_zero]
      · change kummerSecondModTwo F _ = 0
        rw [← h₂, kummerSecond_natural ι, classNormFive ι σ distinct,
          (concretePair_norm x).2, map_zero]
    rw [← splitFive lt li ldeg (onModTwo lt (onModTwo (descentPointMap ι)
      (concretePair x))), h, map_zero]

  have hinj : Function.Injective ((unitClassMap ι).comp
      ((kummerFirstModTwo DescentField).comp concretePair)) := by
    rw [concretePair_first]
    exact localPointFirstSpan ι q ρ card surj four two nz t ht e
  have localinj : Function.Injective ((kummerFirstModTwo F).comp (loc.comp concretePair)) := by
    intro x y h
    change kummerFirstModTwo F (onModTwo (descentPointMap ι) (concretePair x)) =
      kummerFirstModTwo F (onModTwo (descentPointMap ι) (concretePair y)) at h
    rw [kummerFirst_natural ι, kummerFirst_natural ι] at h
    exact hinj h
  refine ⟨proj.1,proj.2,vanish,localinj,?_⟩
  rintro x ⟨z,hz⟩
  have hres : loc (onModTwo incl z) = onModTwo li (onModTwo base z) := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective z
    exact congrArg (fun u : L => (QuotientAddGroup.mk u : ModTwo L)) (res y)
  have hzero : onModTwo base z = 0 := by
    rw [← splitFive lt li ldeg (onModTwo base z), ← hres, hz]
    exact vanish x
  apply localinj
  simp only [LinearMap.comp_apply, ← hz, hres, hzero, map_zero]
end
end Q484.Curve
