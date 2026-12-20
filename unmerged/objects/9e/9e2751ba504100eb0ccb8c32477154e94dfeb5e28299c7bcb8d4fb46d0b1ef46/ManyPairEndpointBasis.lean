import Q484.JointCrystal.ManyPairEndpointLabel
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2100000
variable {L F K G : Type} [Field L] [CharZero L] [Field F] [CharZero F] [DecidableEq F]
  [Algebra L F] [Field K] [CharZero K] [DecidableEq K] [Algebra L K] [AddCommGroup G]
  (W : WeierstrassCurve.Affine L) [W.IsElliptic] (σ : F →ₐ[L] K) {N m : ℕ}
local notation "D" => (markedShort (W.c₄/12) (W.c₆/216))
local notation "B" => (W.baseChange K)
variable (v : killedBy (N*m) (W.baseChange K).Point ≃+ killedBy (N*m) G)

variable [NeZero N] (β : killedBy N ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (card : Nat.card {P : G // N • P = 0} = N^2)

def manyPairEndpointHom : killedBy N ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F).Point →+ killedBy N G := by
  let f : killedBy N ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F).Point →+ killedBy (N*m) (B).Point :=
    { toFun := manyPairEndpointPoint W σ
      map_zero' := by
        apply Subtype.ext
        change Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm 0) = 0
        rw [map_zero,map_zero]
      map_add' := by
        intro p q
        apply Subtype.ext
        change Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm (p.val+q.val)) =
          Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm p.val) +
          Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm q.val)
        rw [map_add,map_add] }
  let t := (killedBy (N*m) G).subtype.comp (v.toAddMonoidHom.comp f)
  exact t.codRestrict (killedBy N G) (fun p => by
    change N • t p = 0
    rw [← map_nsmul,show N • p = 0 from Subtype.ext p.property,map_zero])

def manyPairEndpointBasis : (ZMod N × ZMod N) ≃+ killedBy N G := by
  let h := manyPairEndpointHom W σ v
  have inj : Function.Injective h := by
    intro p q hq
    have hh := congrArg Subtype.val hq
    have he : v (manyPairEndpointPoint W σ p) = v (manyPairEndpointPoint W σ q) :=
      Subtype.ext hh
    exact Subtype.ext ((entry75ShortBaseChange W F).symm.injective
      (Point.map_injective (W' := W) σ (congrArg Subtype.val (v.injective he))))
  have size : Nat.card (killedBy N G) = N^2 := card
  letI : Finite (killedBy N G) := Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ (NeZero.ne N))
  have eq : Nat.card (killedBy N ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F).Point) = Nat.card (killedBy N G) := by
    rw [Nat.card_congr β.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,size,pow_two]
  exact β.symm.trans (AddEquiv.ofBijective h ((Nat.bijective_iff_injective_and_card h).mpr ⟨inj,eq⟩))

theorem manyPairEndpointBasis_spec (x : ZMod N × ZMod N) :
    (manyPairEndpointBasis W σ v β card x).val = manyPairEndpointLabel W σ v (β.symm x) := rfl

#print axioms manyPairEndpointBasis_spec
end
end Q484.JointCrystal



