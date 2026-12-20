import Q484.MixedSlots.ThreeShiftLabels
import Q484.MixedSlots.ThreeGridTorsionEval
import Q484.MixedSlots.ThreeGridBetaRead
import Q484.MixedSlots.ThreeShiftBeta
import Q484.MixedSlots.ThreeGridVector
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N D : ℕ} [NeZero N] {ι : Type} {E : ι → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  (slot : ι → Fin 2 ↪ Fin D)
  {A : Type} (t : Multiplicative (Fin D → ZMod N) ≃ A)
  {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
  (U : (M ≃ₐ[K] M) →* (Matrix (Fin D) (Fin D) (ZMod N))ˣ)
open Q484.FourierCut Q484.Smooth Q484.Arch Q484.Mixed Q484.Local
open scoped PeriodPair

theorem threeGridManyModelN6 [Normal K L]
    (act : ∀ (g : L ≃ₐ[K] L) i (x : Fin D → ZMod N) k,
      (U (g.restrictNormal M)).val.mulVec x (slot i k) =
        ((d i).finiteMatrix N (NeZero.ne N) g).mulVec (fun l => x (slot i l)) k)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (param : ∀ i, threeShiftParam (E := fun _ => E i) (fun _ => d i) (fun _ => hi i) 0) :
    let trip := fun i => (fun _ : Fin 3 => d i)
    let pp := fun i => threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i) 0
    let T := fun y i => ((d i).basis N (NeZero.ne N)).symm
      ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))
    let coords := fun (x : Fin D → Fin N) (ij : ι × Fin 3) =>
      let i := ij.1
      threeGridVector (threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i))
        (threeShiftArgument (E := fun _ => E i) (trip i) e)
        (threeShiftArgumentSecond e (threeShiftPeriods (E := fun _ => E i) (trip i) (fun _ => hi i)))
        (fun k => (gridPoint (fun a => x (slot i (e a).2)) k : ℂ)) (0,ij.2)
     ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) →
      ∀ y, ∀ i,
      let W := ((E i).baseChange L).baseChange ℂ
      ∃ (g : L ≃ₐ[K] L) (z : Point ((E i).baseChange L) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ c, algebraMap L ℂ (g (algebraMap M L c)) = φ c) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z ((T y i).val) ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z ((T y i).val)),
        ℘[pp i] (z ((T y i).val)), ℘'[pp i] (z ((T y i).val))] j := by
  intro trip pp T coords φ γ hφ
  have onto : Function.Surjective (AlgEquiv.restrictNormalHom M :
      (L ≃ₐ[K] L) →* (M ≃ₐ[K] M)) := AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨g,hg⟩ := onto γ
  change g.restrictNormal M = γ at hg
  subst γ
  intro y i W
  let b := threeGridAction t (U (g.restrictNormal M)) y
  let x := fun k : Fin 6 => residuePoint (t.symm b).toAdd (slot i (e k).2)
  have ha : torsionTranslate N g (T y i) = T b i := by
    apply ((d i).basis N (NeZero.ne N)).injective
    have hb : (t.symm b).toAdd = (U (g.restrictNormal M)).val.mulVec (t.symm y).toAdd := by
      simp [b,threeGridAction]
    unfold T
    rw [AddEquiv.apply_symm_apply,hb,act,act]
    let S : Mat2 (ZMod N) := Matrix.of fun k _ => (t.symm y).toAdd (slot i k)
    have hs := (d i).finiteAction N (NeZero.ne N) g S
    apply Prod.ext
    · exact congrArg (fun X : Mat2 (ZMod N) => X 0 0) hs
    · exact congrArg (fun X : Mat2 (ZMod N) => X 1 0) hs
  have hT : threeShiftComplexPoint (E := fun _ => E i) (trip i) e x 0 =
      threeGridTorsionMap (E i) g (T y i).val := by
    change _ = complexPointEmbedding (E i) L (torsionTranslate N g (T y i)).val
    rw [ha]
    unfold threeShiftComplexPoint
    simp only [x,Equiv.apply_symm_apply]
    rw [← algebraicPeriod_complex (E i) L (d i).exp (d i).Λ (d i).hexp (d i).hinj
      (d i).exactness N (NeZero.ne N) ((d i).ha N (NeZero.ne N))]
    apply congrArg (complexPointEmbedding (E i) L)
    apply congrArg Subtype.val
    apply ((d i).basis N (NeZero.ne N)).injective
    unfold T
    rw [AddEquiv.apply_symm_apply]
    unfold CurveBetti.basis algebraicBettiBasis
    rw [bettiBasis_apply]
    simp [residuePoint,ZMod.natCast_zmod_val]
  obtain ⟨z,η,v,_,shift,add,mem,coord,hv,hz,hη⟩ :=
    threeShiftBeta (E := fun _ => E i) (trip i) e (fun _ => hi i) (fun _ => param i) x 0
      (threeGridTorsionMap (E i) g) (threeGridTorsionInj (E i) g) _ hT
  refine ⟨g,z,η,v,?_,shift,add,mem,coord,hv,?_⟩
  · intro c
    rw [← AlgEquiv.restrictNormal_commutes g M c,hφ]
  · intro j
    rw [hz,hη]
    rfl
#print axioms threeGridManyModelN6
end
end Q484.ChartPhysical
