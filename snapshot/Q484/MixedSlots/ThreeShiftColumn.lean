import Q484.MixedSlots.ThreeShiftReduction
import Q484.CrystalFull.ManyRestriction
import Q484.JointCrystal.CurveTateFinite

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.CrystalFull
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R]

def threeShiftColumn (B : Fin 3 → Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) R :=
  Matrix.of fun i j => if i.1 = j.1 then B i.1 i.2 j.2 else 0

theorem threeShiftColumn_one :
    threeShiftColumn (fun _ => (1 : Matrix (Fin 2) (Fin 2) R)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j <;> simp [threeShiftColumn, Matrix.one_apply, h]

theorem threeShiftColumn_mul (B C : Fin 3 → Matrix (Fin 2) (Fin 2) R) :
    threeShiftColumn (fun i => B i * C i) = threeShiftColumn B * threeShiftColumn C := by
  ext i j
  have he (l : Fin 3 × Fin 2) : threeShiftColumn B i l =
      ∑ k : Fin 2, if l = (i.1,k) then B i.1 i.2 k else 0 := by
    rcases l with ⟨r,u⟩
    by_cases hr : i.1 = r
    · subst r
      simp [threeShiftColumn]
    · simp [threeShiftColumn,hr,Ne.symm hr]
  rw [Matrix.mul_apply]
  simp only [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : i.1 = j.1
  · simp only [threeShiftColumn,Matrix.of_apply,if_pos h,Matrix.mul_apply]
  · simp [threeShiftColumn,h]

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (N : ℕ) [NeZero N]

def threeShiftColumnMatrix (e : Fin 6 ≃ Fin 3 × Fin 2) :
    (L ≃ₐ[K] L) →* Matrix (Fin 6) (Fin 6) (ZMod N) where
  toFun g := (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e
  map_one' := by
    have one (i : Fin 3) : (d i).finiteMatrix N (NeZero.ne N) 1 = 1 :=
      pureBlock_one N ((d i).basis N (NeZero.ne N)) 1 (Γ := L ≃ₐ[K] L)
    simp only [one, threeShiftColumn_one, Matrix.submatrix_one_equiv]
  map_mul' g h := by
    simp only [CurveBetti.finiteMul, threeShiftColumn_mul, Matrix.submatrix_mul_equiv]

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [Normal K M]
  (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val)

include fixed in
theorem threeShiftColumnRepresentation (e : Fin 6 ≃ Fin 3 × Fin 2) :
    ∃ U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ,
      ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
        (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e := by
  let a := threeShiftColumnMatrix d N e
  let b : (L ≃ₐ[K] L) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ := {
    toFun := fun g => ⟨a g, a g⁻¹, by rw [← map_mul,mul_inv_cancel,map_one],
      by rw [← map_mul,inv_mul_cancel,map_one]⟩
    map_one' := Units.ext (map_one a)
    map_mul' := fun g h => Units.ext (map_mul a g h) }
  let res : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have onto : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨U,hU⟩ := descend_finite_action res onto b (by
    intro g hg
    have he (i : Fin 3) : (d i).finiteMatrix N (NeZero.ne N) g =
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
    change (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e =
      (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) 1)).submatrix e e
    simp only [he])
  exact ⟨U, fun g => congrArg Units.val (hU g)⟩

theorem threeShiftColumnReduce (e : Fin 6 ≃ Fin 3 × Fin 2)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
    (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
        (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hd : ℓ ∣ N) (g : L ≃ₐ[K] L) :
    (threeShiftMatrix U hd (g.restrictNormal M)).val =
      (threeShiftColumn (fun i => (d i).finiteMatrix ℓ hℓ g)).submatrix e e := by
  change (U (g.restrictNormal M)).val.map (ZMod.castHom hd (ZMod ℓ)) = _
  rw [hU]
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply, threeShiftColumn, Matrix.of_apply]
  split
  · exact congrArg (fun A : Mat2 (ZMod ℓ) => A (e i).2 (e j).2)
      ((d (e i).1).finiteReduce hℓ (NeZero.ne N) hd g)
  · exact map_zero _

#print axioms threeShiftColumnRepresentation
#print axioms threeShiftColumnReduce
end
end Q484.MixedSlots
