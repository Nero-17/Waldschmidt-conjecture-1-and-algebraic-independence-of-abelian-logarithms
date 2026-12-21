import JMCMInverse
namespace Q484.JointCrystal
theorem cm_two_nonzero_constants (I : Type*) [Nonempty I]
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ a b : I → ZMod n × ZMod n, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  haveI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨fun _ => (1, 0), fun _ => (0, 1), ?_, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrArg Prod.fst (congrFun h i))
  · intro h
    exact one_ne_zero (congrArg Prod.snd (congrFun h i))
  · intro h
    exact one_ne_zero (congrArg Prod.fst (congrFun h i))
end Q484.JointCrystal
