import Q484.Crystal.ExceptionNeroRealizationSourceAction
import Q484.MixedSlots.ThreeShiftColumn
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Height Q484.JointCrystal Q484.CrystalFull
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [Fintype J] {k d₀ : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : I × Fin 4 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (N : ℕ) [NeZero N]

def sourceColumnMatrix (e : Coord I J ≃ Fin d₀) :
    (L ≃ₐ[K] L) →* Matrix (Fin d₀) (Fin d₀) (ZMod N) where
  toFun g := physical w first (fun i => (d i).finiteMatrix N (NeZero.ne N) g) e
  map_one' := by
    have one (i : I × Fin 4) : (d i).finiteMatrix N (NeZero.ne N) 1 = 1 :=
      pureBlock_one N ((d i).basis N (NeZero.ne N)) 1 (Γ := L ≃ₐ[K] L)
    simp only [one, sourceUnit]
  map_mul' g h := by
    simp only [CurveBetti.finiteMul, sourceActionMul]

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [Normal K M]
  (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val)

include fixed in
theorem sourceRepresentation (e : Coord I J ≃ Fin d₀) :
    ∃ U : (M ≃ₐ[K] M) →* (Matrix (Fin d₀) (Fin d₀) (ZMod N))ˣ,
      ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
        physical w first (fun i => (d i).finiteMatrix N (NeZero.ne N) g) e := by
  let a := sourceColumnMatrix w first d N e
  let b : (L ≃ₐ[K] L) →* (Matrix (Fin d₀) (Fin d₀) (ZMod N))ˣ := {
    toFun := fun g => ⟨a g, a g⁻¹, by rw [← map_mul,mul_inv_cancel,map_one],
      by rw [← map_mul,inv_mul_cancel,map_one]⟩
    map_one' := Units.ext (map_one a)
    map_mul' := fun g h => Units.ext (map_mul a g h) }
  let res : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have onto : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨U,hU⟩ := descend_finite_action res onto b (by
    intro g hg
    have he (i : I × Fin 4) : (d i).finiteMatrix N (NeZero.ne N) g =
        (d i).finiteMatrix N (NeZero.ne N) 1 := by
      apply Matrix.ext
      intro k j
      let x := ((d i).basis N (NeZero.ne N)).symm
        ((1 : Mat2 (ZMod N)) 0 j,(1 : Mat2 (ZMod N)) 1 j)
      have hh : torsionTranslate N g x = torsionTranslate N (1 : L ≃ₐ[K] L) x := by
        apply Subtype.ext
        change g • x.val = (1 : L ≃ₐ[K] L) • x.val
        rw [fixed g hg i,one_smul]
      change (if k = 0 then ((d i).basis N (NeZero.ne N) (torsionTranslate N g x)).1 else
        ((d i).basis N (NeZero.ne N) (torsionTranslate N g x)).2) = _
      rw [hh]
      rfl
    rw [← map_one b]
    apply Units.ext
    change physical w first (fun i => (d i).finiteMatrix N (NeZero.ne N) g) e =
      physical w first (fun i => (d i).finiteMatrix N (NeZero.ne N) 1) e
    simp only [he])
  exact ⟨U, fun g => congrArg Units.val (hU g)⟩

theorem sourceReduce (e : Coord I J ≃ Fin d₀)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d₀) (Fin d₀) (ZMod N))ˣ)
    (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
        physical w first (fun i => (d i).finiteMatrix N (NeZero.ne N) g) e)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hd : ℓ ∣ N) (g : L ≃ₐ[K] L) :
    (threeShiftMatrix U hd (g.restrictNormal M)).val =
      physical w first (fun i => (d i).finiteMatrix ℓ hℓ g) e := by
  change (U (g.restrictNormal M)).val.map (ZMod.castHom hd (ZMod ℓ)) = _
  rw [hU]
  ext i j
  simp only [Matrix.map_apply, physical, Matrix.of_apply]
  rcases e.symm i with u | ⟨a,r⟩ <;> rcases e.symm j with v | ⟨b,s⟩
  · exact map_one _
  · exact map_zero _
  · exact map_zero _
  simp only [block]
  split
  · exact congrArg (fun A : Mat2 (ZMod ℓ) => A r s)
      ((d (original w first b)).finiteReduce hℓ (NeZero.ne N) hd g)
  · exact map_zero _


end
end Q484.Crystal.NeroFirstCopy
