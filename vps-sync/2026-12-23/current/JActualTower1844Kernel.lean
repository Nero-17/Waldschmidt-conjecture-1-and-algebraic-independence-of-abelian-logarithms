import JActualTower1814Cokernel
namespace Q484.Curve

theorem tower1844Kernel {P H : Type*} [AddCommGroup P] [AddCommGroup H]
    (embed : P →+ H) (back : H →+ P)
    (n : ℕ) (hn : 0 < n)
    (comp : ∀ y : H, embed (back y) = n • y)
    (revcomp : ∀ x : P, back (embed x) = n • x)
    [Finite {x : P // n • x = 0}]
    {m : ℕ} (generators : (Fin m → ℤ) →+ H)
    (onto : Function.Surjective generators) :
    Finite ↥embed.ker ∧ Finite (H ⧸ embed.range) := by
  constructor
  · let f : ↥embed.ker → {x : P // n • x = 0} :=
      fun x => ⟨x.val, by
        rw [← revcomp]
        have hx : embed x.val = 0 := x.property
        rw [hx, map_zero]⟩
    have hf : Function.Injective f := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : {x : P // n • x = 0} => z.val) h)
    exact Finite.of_injective f hf
  · exact tower1814Cokernel embed back n hn comp generators onto

#print axioms tower1844Kernel
end Q484.Curve
