import Q484.MixedSlots.ThreeShiftColumn
import Q484.MixedSlots.ThreeShiftPeriod
import Q484.MixedSlots.ThreeGridBox

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.ChartPhysical Q484.Mixed WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N : ℕ} [NeZero N] {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  {A : Type} (t : Multiplicative (Fin 6 → ZMod N) ≃ A)

def threeShiftLabel (y : A) (i : Fin 3) : killedBy N (Point ((E i).baseChange L)) :=
  ((d i).basis N (NeZero.ne N)).symm
    ((t.symm y).toAdd (e.symm (i,0)), (t.symm y).toAdd (e.symm (i,1)))

theorem threeShiftLabel_exp (y : A) (i : Fin 3) :
    complexPointEmbedding (E i) L (threeShiftLabel d e t y i).val =
      (d i).exp ((N : ℚ)⁻¹ • (d i).Λ
        ((residuePoint (t.symm y).toAdd (e.symm (i,0))).val,
         (residuePoint (t.symm y).toAdd (e.symm (i,1))).val)) := by
  rw [← algebraicPeriod_complex (E i) L (d i).exp (d i).Λ (d i).hexp (d i).hinj
    (d i).exactness N (NeZero.ne N) ((d i).ha N (NeZero.ne N))]
  apply congrArg (complexPointEmbedding (E i) L)
  apply congrArg Subtype.val
  apply ((d i).basis N (NeZero.ne N)).injective
  unfold threeShiftLabel
  rw [AddEquiv.apply_symm_apply]
  unfold CurveBetti.basis algebraicBettiBasis
  rw [bettiBasis_apply]
  simp [residuePoint,ZMod.natCast_zmod_val]

theorem threeShiftLabel_vec (B : Fin 3 → Mat2 (ZMod N)) (x : Fin 6 → ZMod N)
    (i : Fin 3) (j : Fin 2) :
    ((threeShiftColumn B).submatrix e e).mulVec x (e.symm (i,j)) =
      (B i).mulVec (fun k => x (e.symm (i,k))) j := by
  simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,Equiv.apply_symm_apply]
  have hh (l : Fin 3 × Fin 2) : threeShiftColumn B (i,j) l =
      ∑ k : Fin 2, if l = (i,k) then B i j k else 0 := by
    rcases l with ⟨r,u⟩
    by_cases hr : i = r
    · subst r
      simp [threeShiftColumn]
    · simp [threeShiftColumn,hr,Ne.symm hr]
  have hs := Equiv.sum_comp e (fun l => threeShiftColumn B (i,j) l * x (e.symm l))
  simp only [Equiv.symm_apply_apply] at hs
  rw [hs]
  simp only [hh,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem threeShiftLabels [Normal K L] {M : Type} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M]
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
    (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
      (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e)
    (γ : M ≃ₐ[K] M) :
    ∃ g : L ≃ₐ[K] L, g.restrictNormal M = γ ∧ ∀ y : A, ∀ i : Fin 3,
      let z := threeGridAction t (U γ) y
      torsionTranslate N g (threeShiftLabel d e t y i) = threeShiftLabel d e t z i ∧
      complexPointEmbedding (E i) L (g • (threeShiftLabel d e t y i).val) =
        (d i).exp ((N : ℚ)⁻¹ • (d i).Λ
          ((residuePoint (t.symm z).toAdd (e.symm (i,0))).val,
           (residuePoint (t.symm z).toAdd (e.symm (i,1))).val)) := by
  have onto : Function.Surjective (AlgEquiv.restrictNormalHom M :
      (L ≃ₐ[K] L) →* (M ≃ₐ[K] M)) := AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨g,hg⟩ := onto γ
  change g.restrictNormal M = γ at hg
  subst γ
  refine ⟨g,rfl,?_⟩
  intro y i z
  have hz : (t.symm z).toAdd = (U (g.restrictNormal M)).val.mulVec (t.symm y).toAdd := by
    simp [z,threeGridAction]
  have ha : torsionTranslate N g (threeShiftLabel d e t y i) = threeShiftLabel d e t z i := by
    apply ((d i).basis N (NeZero.ne N)).injective
    unfold threeShiftLabel
    rw [AddEquiv.apply_symm_apply,hz,hU,threeShiftLabel_vec,threeShiftLabel_vec]
    let S : Mat2 (ZMod N) := Matrix.of fun k _ => (t.symm y).toAdd (e.symm (i,k))
    have hs := (d i).finiteAction N (NeZero.ne N) g S
    apply Prod.ext
    · exact congrArg (fun X : Mat2 (ZMod N) => X 0 0) hs
    · exact congrArg (fun X : Mat2 (ZMod N) => X 1 0) hs
  refine ⟨ha,?_⟩
  change complexPointEmbedding (E i) L (torsionTranslate N g (threeShiftLabel d e t y i)).val = _
  rw [ha,threeShiftLabel_exp]

#print axioms threeShiftLabels
end
end Q484.MixedSlots
