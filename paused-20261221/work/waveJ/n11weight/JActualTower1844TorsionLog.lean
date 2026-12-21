import JActualTower1814Cokernel
namespace Q484.Curve

theorem tower1844TorsionLog {P H E L : Type*} [AddCommGroup P] [AddCommGroup H]
    [Field L] [CharZero L] [AddCommGroup E] [Module L E]
    (embed : P →+ H) [Finite embed.ker] (logMap : P →+ E)
    {x y : P} (h : embed x = embed y) : logMap x = logMap y := by
  have hm : x-y ∈ embed.ker := by rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]
  have hz : Nat.card embed.ker • (⟨x-y,hm⟩ : embed.ker) = 0 := card_nsmul_eq_zero'
  have he : Nat.card embed.ker • (x-y) = 0 := congrArg Subtype.val hz
  have hl := congrArg logMap he
  rw [map_nsmul, map_sub, map_zero, ← Nat.cast_smul_eq_nsmul L] at hl
  have hn : (Nat.card embed.ker : L) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥embed.ker)).ne'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hl).resolve_left hn)

#print axioms tower1844TorsionLog
end Q484.Curve
