import Q484.HeightFull.ChosenGeneratorRoot
import Q484.HeightComplex.SchemePeriodBasis
namespace Q484.HeightGrid
open Q484.Height
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {F B A : Type} [Field F] [AddCommGroup B] [AddCommGroup A]
    {N : ℕ} [NeZero N]
theorem chosenTowerRoot (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (σ : F →+* ℂ) :
    ∃ root' : ZMod N ≃+ killedBy N (Additive Fˣ),
      σ ((root' 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) := by
  let c := canonicalBettiRoot ℂ N (NeZero.ne N)
  let f := torsionProjection N (Units.map σ.toMonoidHom).toAdditive
  let a := (c.toAddMonoidHom.comp f).comp root.toAddMonoidHom
  have hi : Function.Injective a := by
    intro x y h
    apply root.injective
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    apply σ.injective
    have hv : f (root x) = f (root y) := c.injective h
    exact congrArg (fun z => (z.val.toMul : ℂ)) hv
  let e := AddEquiv.ofBijective a (Finite.injective_iff_bijective.mp hi)
  refine ⟨e.symm.trans root,?_⟩
  have he : f (root (e.symm 1)) = c.symm 1 := by
    apply c.injective
    rw [c.apply_symm_apply]
    exact e.apply_symm_apply 1
  change ((f (root (e.symm 1))).val.toMul : ℂ) = _
  rw [he]
  have hm := orbit_root_coordinate N ℂ 1
  by_cases h : N = 1
  · subst N
    have hp := (Complex.isPrimitiveRoot_exp 1 one_ne_zero).pow_eq_one
    rw [pow_one] at hp
    rw [hp,Subsingleton.elim (1:ZMod 1) 0,map_zero]
    rfl
  · haveI : Fact (1 < N) := ⟨by have := NeZero.ne N; omega⟩
    simpa [c,ZMod.val_one] using hm

theorem chosenTowerBasis (β : killedBy N B ≃+ ZMod N × ZMod N)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A) (hi : Function.Injective ι)
    (sur : Function.Surjective expE)
    (ker : ∀ x, expE x = 0 ↔ ∃ a : ℤ × ℤ, Ω (a.1,a.2) = x) :
    ∃ β' : killedBy N B ≃+ ZMod N × ZMod N,
      ∀ v : ℤ × ℤ, ι (β'.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
        expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)) := by
  let Λ : ℤ × ℤ →+ ℂ × ℂ :=
    { toFun := fun a => Ω (a.1,a.2)
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [← map_add]
        simp }
  have hinj : Function.Injective Λ := by
    intro a b h
    have hh : ((a.1:ℂ),(a.2:ℂ)) = ((b.1:ℂ),(b.2:ℂ)) := Ω.injective h
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst hh)) (Int.cast_injective (congrArg Prod.snd hh))
  have hn := NeZero.ne N
  let b := periodBasis expE Λ sur hinj ker N hn
  have ha := complexTorsion_card_of_basis N β hn
  have hc := complexTorsion_card_of_basis N b hn
  let e := complexTorsionEquiv N hn ι hi ha hc
  refine ⟨e.trans b,fun v => ?_⟩
  have hv : b (periodProjection expE Λ ker N hn v) = ((v.1 : ZMod N),(v.2 : ZMod N)) :=
    bettiBasis_apply _ _ _ _ _
  change ι (e.symm (b.symm ((v.1 : ZMod N),(v.2 : ZMod N)))).val = _
  rw [← hv,AddEquiv.symm_apply_apply]
  refine (complexTorsionEquiv_symm N hn ι hi ha hc _).trans ?_
  change expE ((N : ℚ)⁻¹ • Ω ((v.1:ℂ),(v.2:ℂ))) = _
  rw [show ((N:ℚ)⁻¹ • Ω ((v.1:ℂ),(v.2:ℂ))) = (N:ℂ)⁻¹ • Ω ((v.1:ℂ),(v.2:ℂ)) by
    ext <;> simp [Rat.smul_def], ← map_smul]
  simp [div_eq_inv_mul]

#print axioms chosenTowerRoot
#print axioms chosenTowerBasis
end
end Q484.HeightGrid
