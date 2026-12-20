import Q484.HeightFull.RankArchGeneratedTorsion
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical Cardinal
set_option maxHeartbeats 3000000
variable {F L : Type} [Field F] [DecidableEq F] [Field L] [DecidableEq L]
noncomputable def rankArchPointCast (E : WeierstrassCurve F) (σ : F →+* L) :
    E.toAffine.Point →+ (E.map σ).toAffine.Point := by
  letI : Algebra F L := σ.toAlgebra
  exact WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId F L)
theorem rankArchPointCastInj (E : WeierstrassCurve F) (σ : F →+* L) :
    Function.Injective (rankArchPointCast E σ) := by
  letI : Algebra F L := σ.toAlgebra
  exact WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F L)
theorem rankArchGeneratedSize [Countable F] (E : WeierstrassCurve F) (σ : F →+* L)
    (τ : F →+* ℂ) {N : ℕ} (pos : 0 < N)
    (card : Nat.card (killedBy N E.toAffine.Point) = N^2)
    (arch : Nat.card (killedBy N (E.map τ).toAffine.Point) = N^2) :
    Nat.card {a : (E.map σ).toAffine.Point // N • a = 0} = N^2 := by
  letI : Algebra F L := σ.toAlgebra
  let f := rankArchPointCast E σ
  suffices Function.Surjective (torsionProjection N f) by
    have inj : Function.Injective (torsionProjection N f) := fun _ _ h =>
      Subtype.ext (rankArchPointCastInj E σ (congrArg Subtype.val h))
    exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj,this⟩)).symm.trans card
  rintro ⟨P,hP⟩
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y hp =>
    let D := IntermediateField.adjoin F ({x,y} : Set L)
    let u : D := ⟨x,IntermediateField.subset_adjoin F _ (by simp)⟩
    let v : D := ⟨y,IntermediateField.subset_adjoin F _ (by simp)⟩
    let a := algebraMap F D
    let b := D.val.toRingHom
    let M := E.map a
    let q : M.toAffine.Point := .some u v ((M.toAffine.map_nonsingular b.injective u v).mp hp)
    let r := rankArchPointCast M b
    have hq : N • q = 0 := by
      apply rankArchPointCastInj M b
      rw [map_nsmul,map_zero]
      exact hP
    have sz : Cardinal.mk D ≤ Cardinal.mk ℂ := by
      haveI : Finite ({x,y} : Set L) := ((Set.finite_singleton y).insert x).to_subtype
      refine (IntermediateField.cardinalMk_adjoin_le F ({x,y} : Set L)).trans ?_
      rw [Cardinal.mk_complex]
      exact (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl).trans
        Cardinal.aleph0_lt_continuum.le
    obtain ⟨i,hi⟩ := receiveEmbedding τ a sz
    have hc : Nat.card (killedBy N (M.map i).toAffine.Point) = N^2 := by
      have e : M.map i = E.map τ := by rw [← hi]; rfl
      rw [e]; exact arch
    letI : Finite (killedBy N (M.map i).toAffine.Point) :=
      Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ pos.ne'))
    let g := torsionProjection N (rankArchPointCast M i)
    have ig : Function.Injective g := fun _ _ h =>
      Subtype.ext (rankArchPointCastInj M i (congrArg Subtype.val h))
    letI := Finite.of_injective g ig
    let h := rankArchPointCast E a
    have ih := rankArchPointCastInj E a
    have im : Function.Injective (torsionProjection N h) := fun _ _ e =>
      Subtype.ext (ih (congrArg Subtype.val e))
    have cm : Nat.card (killedBy N M.toAffine.Point) = N^2 :=
      le_antisymm ((Nat.card_le_card_of_injective _ ig).trans hc.le)
        (card.ge.trans (Nat.card_le_card_of_injective _ im))
    obtain ⟨t,ht⟩ := (complexTorsion_bijective N pos.ne' h ih card cm).2 ⟨q,hq⟩
    have comp (w : E.toAffine.Point) : f w = r (h w) := by cases w <;> rfl
    refine ⟨t,Subtype.ext ?_⟩
    change f t.val = _
    rw [comp,show h t.val = q from congrArg Subtype.val ht]
    rfl
#print axioms rankArchGeneratedSize
end Q484.HeightFull
