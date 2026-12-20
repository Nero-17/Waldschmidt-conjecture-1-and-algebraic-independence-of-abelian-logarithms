import Q484.JointCrystal.ManyPairAxisBasis
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Crystal
open WeierstrassCurve.Affine Q484.HeightFull
set_option maxHeartbeats 2400000
noncomputable section
private theorem axisMovingEquiv
    {L F K G : Type} [Field L] [CharZero L] [Field F] [CharZero F] [DecidableEq F]
    [Algebra L F] [Field K] [CharZero K] [DecidableEq K] [Algebra L K] [AddCommGroup G]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic] (σ : F →ₐ[L] K) {N : ℕ} [NeZero N]
    (v : killedBy N (W.baseChange K).Point ≃+ killedBy N G)
    (card : Nat.card {P : G // N • P = 0} = N^2)
    (β : killedBy N ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N) :
    ∃ t : (ZMod N × ZMod N) ≃+ killedBy N G, ∀ x, t x =
      v (torsionProjection N (Point.map (W' := W) σ)
        (torsionProjection N (entry75ShortBaseChange W F).symm.toAddMonoidHom (β.symm x))) := by
  let f := v.toAddMonoidHom.comp ((torsionProjection N (Point.map (W' := W) σ)).comp
    ((torsionProjection N (entry75ShortBaseChange W F).symm.toAddMonoidHom).comp β.symm.toAddMonoidHom))
  have inj : Function.Injective f := by
    intro x y e
    apply β.symm.injective
    apply Subtype.ext
    apply (entry75ShortBaseChange W F).symm.injective
    apply Point.map_injective (W' := W) σ
    exact congrArg Subtype.val (v.injective e)
  have size : Nat.card (killedBy N G) = N^2 := card
  letI : Finite (killedBy N G) := Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ (NeZero.ne N))
  have eq : Nat.card (ZMod N × ZMod N) = Nat.card (killedBy N G) := by
    rw [Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,size,pow_two]
  exact ⟨AddEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩),fun _ => rfl⟩

variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S)
theorem manyPairAxisMoving
    {L F K : Type} [Field L] [CharZero L] [Field F] [CharZero F] [DecidableEq F]
    [Algebra L F] [Field K] [CharZero K] [DecidableEq K] [Algebra L K]
    {G : Option S → Type} [∀ i, AddCommGroup (G i)]
    (W W' : Option S → WeierstrassCurve.Affine L) [∀ i, (W i).IsElliptic] [∀ i, (W' i).IsElliptic]
    (σ : F →ₐ[L] K) {N : ℕ} [NeZero N]
    (v : ∀ i, killedBy N ((W i).baseChange K).Point ≃+ killedBy N (G i))
    (v' : ∀ i, killedBy N ((W' i).baseChange K).Point ≃+ killedBy N (G i))
    (card : ∀ i, Nat.card {P : G i // N • P = 0} = N^2)
    (β : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (β' : ∀ i, killedBy N ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (P : (Fin d → ZMod N) → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (P' : (Fin d → ZMod N) → ManyNodePoints (fun i => markedShort ((W' i).c₄/12) ((W' i).c₆/216)) F N)
    (hp : ∀ y i j, (β i).symm (manyPairAxisCol h N y i j) = P y i j)
    (hp' : ∀ y i j, (β' i).symm (manyPairAxisCol h N y i j) = P' y i j) :
    ∃ t r : ∀ i, (ZMod N × ZMod N) ≃+ killedBy N (G i),
    let shift := manyPairAxisPerm h N t r
    ∀ y,
      (manyPairValid P (shift.symm y).toAdd ↔ manyPairValid P' y.toAdd) ∧
      (manyPairValid P' y.toAdd → ∃ T : ∀ j : Option S × Fin 2, G j.1,
        (∀ j, N • T j = 0) ∧ (∀ j, T j ≠ 0) ∧
        (∀ j, T j = (v j.1 (torsionProjection N (Point.map (W' := W j.1) σ)
          (torsionProjection N (entry75ShortBaseChange (W j.1) F).symm.toAddMonoidHom
            (P (shift.symm y).toAdd j.1 j.2)))).val) ∧
        (∀ j, T j = (v' j.1 (torsionProjection N (Point.map (W' := W' j.1) σ)
          (torsionProjection N (entry75ShortBaseChange (W' j.1) F).symm.toAddMonoidHom
            (P' y.toAdd j.1 j.2)))).val)) := by
  choose t ht using fun i => axisMovingEquiv (W i) σ (v i) (card i) (β i)
  choose r hr using fun i => axisMovingEquiv (W' i) σ (v' i) (card i) (β' i)
  let shift := manyPairAxisPerm h N t r
  refine ⟨t,r,fun y => ?_⟩
  have eq (i : Option S) (j : Fin 2) := manyPairAxisPerm_col h N t r y i j
  have nz (i : Option S) (j : Fin 2) :
      (P (shift.symm y).toAdd i j).val ≠ 0 ↔ (P' y.toAdd i j).val ≠ 0 := by
    rw [← hp,← hp']
    have sub {A : Type} [AddCommGroup A] (a : killedBy N A) : a.val = 0 ↔ a = 0 :=
      ⟨fun e => Subtype.ext e,fun e => by rw [e]; rfl⟩
    rw [Ne,Ne,sub,sub,map_eq_zero_iff _ (β i).symm.injective,map_eq_zero_iff _ (β' i).symm.injective,
      ← map_eq_zero_iff (t i) (t i).injective,← map_eq_zero_iff (r i) (r i).injective]
    exact not_congr (congrArg (· = 0) (eq i j) |>.to_iff)
  refine ⟨⟨fun a i j => (nz i j).mp (a i j),fun a i j => (nz i j).mpr (a i j)⟩,?_⟩
  intro valid
  refine ⟨fun j => (r j.1 (manyPairAxisCol h N y.toAdd j.1 j.2)).val,
    fun j => (r j.1 (manyPairAxisCol h N y.toAdd j.1 j.2)).property,?_,?_,?_⟩
  · rintro ⟨i,j⟩ z
    have e : r i (manyPairAxisCol h N y.toAdd i j) = 0 := Subtype.ext z
    rw [map_eq_zero_iff _ (r i).injective] at e
    apply valid i j
    rw [← hp',e,map_zero]
    rfl
  · rintro ⟨i,j⟩
    change (r i (manyPairAxisCol h N y.toAdd i j)).val = _
    rw [← eq i j,ht,← hp]
  · rintro ⟨i,j⟩
    change (r i (manyPairAxisCol h N y.toAdd i j)).val = _
    rw [hr,← hp']
#print axioms manyPairAxisMoving
end
end Q484.JointCrystal
