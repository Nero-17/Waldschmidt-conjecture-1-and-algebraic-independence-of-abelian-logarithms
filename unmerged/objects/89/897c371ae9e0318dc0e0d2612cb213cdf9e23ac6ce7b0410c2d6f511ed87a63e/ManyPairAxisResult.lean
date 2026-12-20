import Q484.JointCrystal.ManyPairAxisCoords
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal Q484.Smooth Q484.Height
open WeierstrassCurve.Affine Q484.HeightFull
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S)
theorem manyPairAxisResult
    {L F K : Type} [Field L] [CharZero L] [Field F] [CharZero F] [DecidableEq F]
    [Algebra L F] [NormedField K] [CharZero K] [DecidableEq K] [Algebra L K]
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
      σ (a.B j) = B' j.1 T)
    (hx : ∀ y, (av y).X = 0) (hx' : ∀ y, (a'v y).X = 0)
    (out : Values (F:=F) (fun _ : Option S × Fin 2 => Empty) →
      Values (F:=F) (fun _ : Option S × Fin 2 => Empty) → Prop)
    (finish :
      let E₀ := fun i => (W' i).baseChange K
      let E₁ := fun i => (W i).baseChange K
    ∀ (a a₁v : Values (F:=F) (fun _ : Option S × Fin 2 => Empty)) (_ : a.X = 0) (_ : a₁v.X = 0)
      (T : ∀ j : Option S × Fin 2, (D j.1).toAffine.Point)
      (_ : ∀ j, N • T j = 0) (_ : ∀ j, T j ≠ 0),
    (∀ j : Option S × Fin 2, let P := jetLabelPoint (v' j.1) (T j)
                           let Q := jetLabelPoint (v j.1) (T j)
                           σ (a.W j) = affineCoords (E₀ j.1) P false + (E₀ j.1).b₂/12 ∧
                           σ (a.W' j) = 2*affineCoords (E₀ j.1) P true + (E₀ j.1).a₁ * affineCoords (E₀ j.1) P false + (E₀ j.1).a₃ ∧
                           σ (a.B j) = B' j.1 (T j) ∧
                           σ (a₁v.W j) = affineCoords (E₁ j.1) Q false + (E₁ j.1).b₂/12 ∧
                           σ (a₁v.W' j) = 2*affineCoords (E₁ j.1) Q true + (E₁ j.1).a₁ * affineCoords (E₁ j.1) Q false + (E₁ j.1).a₃ ∧
                           σ (a₁v.B j) = B j.1 (T j)) →
      out a a₁v) :
    ∃ t r : ∀ i, (ZMod N × ZMod N) ≃+ killedBy N (D i).toAffine.Point,
    let shift := manyPairAxisPerm h N t r
    ∀ y,
      (manyPairValid P (shift.symm y).toAdd ↔ manyPairValid P' y.toAdd) ∧
      (manyPairValid P' y.toAdd → out (a'v y.toAdd) (av (shift.symm y).toAdd)) := by
  obtain ⟨t,r,hr⟩ := manyPairAxisCoords h D W W' σ v v' card β β' P P' hp hp' B B' av a'v tr tr'
  refine ⟨t,r,fun y => ⟨(hr y).1,fun ok => ?_⟩⟩
  obtain ⟨T,ht,nt,coords⟩ := (hr y).2 ok
  exact finish _ _ (hx' _) (hx _) T ht nt coords
#print axioms manyPairAxisResult
end
end Q484.JointCrystal
