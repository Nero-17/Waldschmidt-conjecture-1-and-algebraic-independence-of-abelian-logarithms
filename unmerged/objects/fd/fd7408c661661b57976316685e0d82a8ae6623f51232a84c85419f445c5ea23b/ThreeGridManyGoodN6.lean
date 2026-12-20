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

theorem threeGridManyGoodN6 [Normal K L]
    (act : ∀ (g : L ≃ₐ[K] L) i (x : Fin D → ZMod N) k,
      (U (g.restrictNormal M)).val.mulVec x (slot i k) =
        ((d i).finiteMatrix N (NeZero.ne N) g).mulVec (fun l => x (slot i l)) k)
    :
    let T := fun y i => ((d i).basis N (NeZero.ne N)).symm
      ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))
    let regular := fun x : Fin D → Fin N => ∀ i, ((x (slot i 0)).val : ZMod N) ≠ 0 ∨
      ((x (slot i 1)).val : ZMod N) ≠ 0
    let good := fun y => regular (residuePoint (t.symm y).toAdd)
    (∀ (g : L ≃ₐ[K] L) i, (U (g.restrictNormal M)).val.submatrix (slot i) (slot i) =
      (d i).finiteMatrix N (NeZero.ne N) g) ∧
    (∀ y, good y → ∀ i, N • (T y i).val = 0) ∧
    (∀ y, good y → ∀ i, (T y i).val ≠ 0) ∧
    (∀ γ : M ≃ₐ[K] M, ∀ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd)) := by
  intro T regular good
  have read (x : Fin D → ZMod N) : regular (residuePoint x) ↔
      ∀ i, x (slot i 0) ≠ 0 ∨ x (slot i 1) ≠ 0 := by
    simp [regular,residuePoint,ZMod.natCast_zmod_val]
  refine ⟨?_,fun y _ i => (T y i).property,?_,?_⟩
  · intro g i
    ext k l
    have h := act g i (fun j => if j = slot i l then 1 else 0) k
    simpa [Matrix.mulVec,dotProduct,(slot i).injective.eq_iff] using h
  · intro y hy i h
    have he : T y i = 0 := Subtype.ext h
    have z := congrArg ((d i).basis N (NeZero.ne N)) he
    unfold T at z
    rw [AddEquiv.apply_symm_apply,map_zero ((d i).basis N (NeZero.ne N))] at z
    exact ((read _).mp hy i).elim (fun hn => hn (congrArg Prod.fst z))
      (fun hn => hn (congrArg Prod.snd z))
  · have forward (γ : M ≃ₐ[K] M) (x : Fin D → ZMod N) (i : ι)
        (h : x (slot i 0) = 0 ∧ x (slot i 1) = 0) (k : Fin 2) :
        (U γ).val.mulVec x (slot i k) = 0 := by
      have onto : Function.Surjective (AlgEquiv.restrictNormalHom M :
          (L ≃ₐ[K] L) →* (M ≃ₐ[K] M)) := AlgEquiv.restrictNormalHom_surjective L
      obtain ⟨g,hg⟩ := onto γ
      change g.restrictNormal M = γ at hg
      subst γ
      rw [act]
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,h.1,h.2]
    intro γ y
    let x := (t.symm y).toAdd
    have hp : (t.symm (threeGridAction t (U γ) y)).toAdd = (U γ).val.mulVec x := by
      simp [threeGridAction,x]
    change regular (residuePoint x) ↔ _
    rw [hp,read,read]
    apply forall_congr'
    intro i
    constructor
    · intro h
      by_contra! hz
      have back (k : Fin 2) : x (slot i k) = 0 := by
        have hk := forward γ⁻¹ ((U γ).val.mulVec x) i hz k
        simpa [map_inv,Matrix.mulVec_mulVec] using hk
      exact h.elim (fun hn => hn (back 0)) (fun hn => hn (back 1))
    · intro h
      by_contra! hz
      exact h.elim (fun hn => hn (forward γ x i hz 0)) (fun hn => hn (forward γ x i hz 1))
#print axioms threeGridManyGoodN6
end
end Q484.ChartPhysical


