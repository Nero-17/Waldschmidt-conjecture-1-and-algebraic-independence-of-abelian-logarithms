import Q484.HeightFull.ChosenTowerOrientation
import Q484.Division.Minimal
import Q484.Height.RootTower
import Q484.Height.ColumnSplitField
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division
set_option maxHeartbeats 800000
variable {K Ω J : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]

theorem rankStopMassRootAt [Nonempty J] (τ : Ω →ₐ[K] ℂ) (F : IntermediateField K Ω)
    (N : ℕ) [NeZero N]
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω) (hi : Function.Injective i)
    (gal : ∀ (σ : Ω ≃ₐ[K] Ω) (z : Ωˣ), σ • i (fun _ => Additive.ofMul z) =
      i (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z)))
    (split : Function.Surjective (torsionProjection N (towerPoints K F Ω G))) :
    ∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      ((τ.comp F.val).restrictScalars ℚ) ((root 1).val.toMul : F) =
        Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) := by
  letI : Algebra Ω ℂ := τ.toRingHom.toAlgebra
  let z := canonicalRoot Ω N (NeZero.ne N)
  have hz : z ^ N = 1 := (canonicalRoot_primitive Ω N (NeZero.ne N)).pow_eq_one
  have ht : N • i (fun _ => Additive.ofMul z) = 0 := by
    rw [← map_nsmul,← map_zero i]
    apply congrArg i
    funext j
    exact congrArg Additive.ofMul hz
  obtain ⟨y,hy⟩ := split ⟨_,ht⟩
  have he : towerPoints K F Ω G y.val = i (fun _ => Additive.ofMul z) :=
    congrArg Subtype.val hy
  have mem : (z : Ω) ∈ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F,IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hf := fixingSubgroup_smul_tower G F σ hσ y.val
    rw [he,gal] at hf
    exact congrArg (fun a : Additive Ωˣ => (a.toMul : Ω))
      (congrFun (hi hf) (Classical.arbitrary J))
  let ρ := τ.comp F.val
  letI : Algebra F ℂ := ρ.toRingHom.toAlgebra
  have nz : (⟨z,mem⟩ : F) ≠ 0 := by
    intro h
    exact z.ne_zero (congrArg Subtype.val h)
  let u := Units.mk0 (⟨z,mem⟩ : F) nz
  have hu : algebraMap F ℂ (u : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) :=
    canonicalRoot_spec Ω N (NeZero.ne N)
  have prim := complexRoot_primitive N u hu (NeZero.ne N)
  let b : killedBy N (Additive Fˣ) ≃+ ZMod N := by
    refine (killedUnitsRoots N F).trans ?_
    rw [← prim.zpowers_eq]
    exact prim.zmodEquivZPowers.symm
  exact Q484.HeightGrid.chosenTowerRoot b.symm ρ.toRingHom

theorem rankStopMassRoot [Nonempty J] (τ : Ω →ₐ[K] ℂ)
    (fields : ℕ → IntermediateField K Ω) (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω) (hi : Function.Injective i)
    (gal : ∀ (σ : Ω ≃ₐ[K] Ω) (z : Ωˣ), σ • i (fun _ => Additive.ofMul z) =
      i (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z)))
    (split : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (fields t) Ω G))) :
    ∃ root : ∀ t, ZMod (N t) ≃+ killedBy (N t) (Additive (fields t)ˣ),
      ∀ t, ((τ.comp (fields t).val).restrictScalars ℚ) ((root t 1).val.toMul : fields t) =
        Complex.exp (2 * Real.pi * Complex.I / (N t:ℂ)) := by
  exact Classical.axiomOfChoice (fun t => rankStopMassRootAt τ (fields t) (N t) i hi gal (split t))

#print axioms rankStopMassRoot
end Q484.Height
