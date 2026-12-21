import Q484.SignedFull.KatoTateActual28

namespace Q484.Signed
open Q484.Height

variable {G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]

private theorem katoScalar29 (g : G) (n : ℕ) (x : E) :
    n • (g • x) = g • (n • x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, ih, smul_add]

scoped instance katoKilledAction29 (N : ℕ) : DistribMulAction G (killedBy N E) where
  smul g x := ⟨g • x.val, by
    have hx : N • x.val = 0 := x.property
    change N • (g • x.val) = 0
    rw [katoScalar29, hx, smul_zero]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g : g • (0 : E) = 0)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

theorem katoKilled_smul29 (N : ℕ) (g : G) (x : killedBy N E) :
    (g • x).val = g • x.val := rfl

scoped instance katoTateAction29 (p : ℕ) : DistribMulAction G (katoTateActual28 p E) where
  smul g t := ⟨fun n => g • t.val n, by
    intro n
    change p • (g • (t.val (n+1)).val) = g • (t.val n).val
    have ht : p • (t.val (n+1)).val = (t.val n).val := t.property n
    rw [katoScalar29, ht]⟩
  one_smul t := Subtype.ext (funext fun n => one_smul G (t.val n))
  mul_smul g h t := Subtype.ext (funext fun n => mul_smul g h (t.val n))
  smul_zero g := by
    apply Subtype.ext
    funext n
    exact (smul_zero g : g • (0 : killedBy (p ^ n) E) = 0)
  smul_add g t u := Subtype.ext (funext fun n => smul_add g (t.val n) (u.val n))

theorem katoTateProj_smul29 (p n : ℕ) (g : G) (t : katoTateActual28 p E) :
    katoTateProj28 p E n (g • t) = g • katoTateProj28 p E n t := rfl

#print axioms katoTateAction29
#print axioms katoTateProj_smul29
end Q484.Signed
