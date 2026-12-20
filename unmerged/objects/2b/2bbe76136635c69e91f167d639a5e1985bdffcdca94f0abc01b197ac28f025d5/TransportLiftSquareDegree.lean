import Q484.CrystalFull.TransportLiftSquareFixed
namespace Q484.Crystal
theorem transport_finite_degree (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Finite k] [CharP k p] : ∃ d : ℕ, Nat.card k = p^d := by
  letI := Fintype.ofFinite k
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  refine ⟨Module.finrank (ZMod p) k,?_⟩
  rw [Module.card_eq_pow_finrank (K:=ZMod p),Nat.card_eq_fintype_card,ZMod.card]
#print axioms transport_finite_degree
end Q484.Crystal
