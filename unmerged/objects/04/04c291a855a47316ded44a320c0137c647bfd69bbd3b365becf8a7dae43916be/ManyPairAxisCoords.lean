import Q484.JointCrystal.ManyPairAxisMoving
import Q484.JointCrystal.ManyPairMovingBase
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal Q484.Smooth Q484.Height
open WeierstrassCurve.Affine Q484.HeightFull
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S)
theorem manyPairAxisCoords
    {L F K : Type} [Field L] [CharZero L] [Field F] [CharZero F] [DecidableEq F]
    [Algebra L F] [Field K] [CharZero K] [DecidableEq K] [Algebra L K]
    {k : Type} [Field k] [DecidableEq k] (D : Option S → WeierstrassCurve k)
    (W W' : Option S → WeierstrassCurve.Affine L) [∀ i, (W i).IsElliptic] [∀ i, (W' i).IsElliptic]
    (σ : F →ₐ[L] K) {N : ℕ} [NeZero N]
    (v : ∀ i, killedBy N ((W i).baseChange K).Point ≃+ killedBy N (D i).toAffine.Point)
    (v' : ∀ i, killedBy N ((W' i).baseChange K).Point ≃+ killedBy N (D i).toAffine.Point)
    (card : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2)
    (β : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (β' : ∀ i, killedBy N ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (P : (Fin d → ZMod N) → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (P' : (Fin d → ZMod N) → ManyNodePoints (fun i => markedShort ((W' i).c₄/12) ((W' i).c₆/216)) F N)
    (hp : ∀ y i j, (β i).symm (manyPairAxisCol h N y i j) = P y i j)
    (hp' : ∀ y i j, (β' i).symm (manyPairAxisCol h N y i j) = P' y i j)

    (B B' : ∀ i, (D i).toAffine.Point → K)
    (av a'v : (Fin d → ZMod N) → Values (F:=F) (fun _ : Option S × Fin 2 => Empty))
    (tr : ∀ (y : Fin d → ZMod N), manyPairValid P y →
      ∀ (j : Option S × Fin 2) (T : (D j.1).toAffine.Point),
      T = (v j.1 (torsionProjection N (Point.map (W' := W j.1) σ)
        (torsionProjection N (entry75ShortBaseChange (W j.1) F).symm.toAddMonoidHom
          (P y j.1 j.2)))).val →
      let a := av y
      let E := (W j.1).baseChange K
      let A := jetLabelPoint (v j.1) T
      σ (a.W j) = affineCoords E A false + E.b₂/12 ∧
      σ (a.W' j) = 2*affineCoords E A true + E.a₁ * affineCoords E A false + E.a₃ ∧
      σ (a.B j) = B j.1 T)
    (tr' : ∀ (y : Fin d → ZMod N), manyPairValid P' y →
      ∀ (j : Option S × Fin 2) (T : (D j.1).toAffine.Point),
      T = (v' j.1 (torsionProjection N (Point.map (W' := W' j.1) σ)
        (torsionProjection N (entry75ShortBaseChange (W' j.1) F).symm.toAddMonoidHom
          (P' y j.1 j.2)))).val →
      let a := a'v y
      let E := (W' j.1).baseChange K
      let A := jetLabelPoint (v' j.1) T
      σ (a.W j) = affineCoords E A false + E.b₂/12 ∧
      σ (a.W' j) = 2*affineCoords E A true + E.a₁ * affineCoords E A false + E.a₃ ∧
      σ (a.B j) = B' j.1 T) :
    ∃ t r : ∀ i, (ZMod N × ZMod N) ≃+ killedBy N (D i).toAffine.Point,
    let shift := manyPairAxisPerm h N t r
    ∀ y,
      (manyPairValid P (shift.symm y).toAdd ↔ manyPairValid P' y.toAdd) ∧
      (manyPairValid P' y.toAdd → ∃ T : ∀ j : Option S × Fin 2, (D j.1).toAffine.Point,
        (∀ j, N • T j = 0) ∧ (∀ j, T j ≠ 0) ∧
        ∀ j : Option S × Fin 2,
          let a := a'v y.toAdd
          let a₁v := av (shift.symm y).toAdd
          let E₀ := fun i => (W' i).baseChange K
          let E₁ := fun i => (W i).baseChange K
          let P := jetLabelPoint (v' j.1) (T j)
          let Q := jetLabelPoint (v j.1) (T j)
          σ (a.W j) = affineCoords (E₀ j.1) P false + (E₀ j.1).b₂/12 ∧
          σ (a.W' j) = 2*affineCoords (E₀ j.1) P true + (E₀ j.1).a₁ * affineCoords (E₀ j.1) P false + (E₀ j.1).a₃ ∧
          σ (a.B j) = B' j.1 (T j) ∧
          σ (a₁v.W j) = affineCoords (E₁ j.1) Q false + (E₁ j.1).b₂/12 ∧
          σ (a₁v.W' j) = 2*affineCoords (E₁ j.1) Q true + (E₁ j.1).a₁ * affineCoords (E₁ j.1) Q false + (E₁ j.1).a₃ ∧
          σ (a₁v.B j) = B j.1 (T j)) := by
  obtain ⟨t,r,hr⟩ := manyPairAxisMoving h W W' σ v v' card β β' P P' hp hp'
  refine ⟨t,r,fun y => ⟨(hr y).1,fun ok => ?_⟩⟩
  obtain ⟨T,ht,nt,ht₁,ht₀⟩ := (hr y).2 ok
  refine ⟨T,ht,nt,fun j => ?_⟩
  obtain ⟨x,y₀,b⟩ := tr' _ ok j (T j) (ht₀ j)
  exact ⟨x,y₀,b,tr _ ((hr y).1.mpr ok) j (T j) (ht₁ j)⟩
#print axioms manyPairAxisCoords
end
end Q484.JointCrystal
