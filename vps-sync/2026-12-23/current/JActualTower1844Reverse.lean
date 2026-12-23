import JActualTower1814Cokernel
namespace Q484.Curve

theorem tower1844Reverse {P H : Type*} [AddCommGroup P] [AddCommGroup H]
    (embed : P →+ H) (back : H →+ P)
    (n : ℕ) (hn : 0 < n)
    (comp : ∀ x, embed (back x) = n • x)
    [Finite embed.ker] :
    ∃ (back' : H →+ P) (m : ℕ), 0 < m ∧
      (∀ x, embed (back' x) = m • x) ∧
      (∀ x, back' (embed x) = m • x) := by
  let k := Nat.card embed.ker
  have hk : 0 < k := Nat.card_pos
  refine ⟨k • back, k * n, Nat.mul_pos hk hn, ?_, ?_⟩
  · intro x
    change embed (k • back x) = (k * n) • x
    rw [map_nsmul, comp, mul_smul]
  · intro x
    have hmem : back (embed x) - n • x ∈ embed.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, comp, map_nsmul, sub_self]
    let z : embed.ker := ⟨back (embed x) - n • x, hmem⟩
    have hz : k • z = 0 := card_nsmul_eq_zero'
    have hz' : k • (back (embed x) - n • x) = 0 := congrArg Subtype.val hz
    change k • back (embed x) = (k * n) • x
    rw [mul_smul]
    exact sub_eq_zero.mp (by rwa [nsmul_sub] at hz')

#print axioms tower1844Reverse
end Q484.Curve
