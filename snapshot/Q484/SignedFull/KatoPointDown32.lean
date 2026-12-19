import Q484.SignedFull.KatoPointBasis30

namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
local notation "Ω" => AlgebraicClosure ℚ

def katoPointDown32 (p n : ℕ) (E : Type*) [AddCommGroup E] :
    killedBy (p^(n+1)) E →+ killedBy (p^n) E where
  toFun x := ⟨p • x.val, by
    change (p^n : ℕ) • (p • x.val) = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩
  map_zero' := Subtype.ext (smul_zero p)
  map_add' x y := Subtype.ext (smul_add p x.val y.val)

theorem katoPointDown32_compat (p n : ℕ) {E : Type*} [AddCommGroup E]
    (t : katoTateActual28 p E) :
    katoPointDown32 p n E (t.val (n+1)) = t.val n :=
  Subtype.ext (t.property n)

def katoPointKernel32 (p n : ℕ) (E : Type*) [AddCommGroup E] :
    (katoPointDown32 p n E).ker ≃ killedBy p E where
  toFun x := ⟨x.val.val, by
    have h : katoPointDown32 p n E x.val = 0 := x.property
    exact congrArg (fun z : killedBy (p^n) E => z.val) h⟩
  invFun y := ⟨⟨y.val, by
    change (p^(n+1) : ℕ) • y.val = 0
    rw [pow_succ, mul_smul, show p • y.val = 0 from y.property, smul_zero]⟩, by
    apply AddMonoidHom.mem_ker.mpr
    exact Subtype.ext y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (p : ℕ) [Fact p.Prime] {W : WeierstrassCurve.Affine ℚ}
    [DecidableEq Ω] [Algebra Ω ℂ]

theorem katoPointCard32 (betti : CurveBetti W Ω) (n : ℕ) :
    Nat.card (killedBy (p^n) (Point (W.baseChange Ω))) = (p^n)^2 := by
  letI : NeZero (p^n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (katoPointBasis30 p betti n).toEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card, sq]

theorem katoPointKernelCard32 (betti : CurveBetti W Ω) (n : ℕ) :
    Nat.card (katoPointDown32 p n (Point (W.baseChange Ω))).ker = p^2 := by
  rw [Nat.card_congr (katoPointKernel32 p n (Point (W.baseChange Ω)))]
  simpa only [pow_one] using katoPointCard32 p betti 1

theorem katoPointDownSurj32 (betti : CurveBetti W Ω) (n : ℕ) :
    Function.Surjective (katoPointDown32 p n (Point (W.baseChange Ω))) := by
  let E := Point (W.baseChange Ω)
  let f := katoPointDown32 p n E
  letI : Finite (killedBy (p^n) E) := katoPointFinite30 p betti n
  letI : Finite (killedBy (p^(n+1)) E) := katoPointFinite30 p betti (n+1)
  have h : Nat.card f.range * p^2 = Nat.card (killedBy (p^n) E) * p^2 := by
    calc
      Nat.card f.range * p^2 = Nat.card ((killedBy (p^(n+1)) E) ⧸ f.ker) * Nat.card f.ker := by
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
          show Nat.card f.ker = p^2 from katoPointKernelCard32 p betti n]
      _ = Nat.card (killedBy (p^(n+1)) E) :=
        (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).symm
      _ = Nat.card (killedBy (p^n) E) * p^2 := by
        rw [katoPointCard32 p betti (n+1), katoPointCard32 p betti n, pow_succ p n, mul_pow]
  have hc := Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos 2) h
  letI : Fintype (killedBy (p^n) E) := Fintype.ofFinite _
  letI : Fintype f.range := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  have hs : Function.Surjective f.range.subtype :=
    (Fintype.bijective_iff_injective_and_card f.range.subtype).mpr
      ⟨Subtype.val_injective, hc⟩ |>.surjective
  intro x
  obtain ⟨z,hz⟩ := hs x
  obtain ⟨y,hy⟩ := z.property
  exact ⟨y,hy.trans hz⟩

#print axioms katoPointDownSurj32
#print axioms katoPointKernelCard32
end Q484.Signed
