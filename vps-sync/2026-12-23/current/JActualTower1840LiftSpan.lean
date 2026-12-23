import JActualTower1814Cokernel
namespace Q484.Curve

theorem tower1840LiftSpan {L E G P : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module L E] [AddCommGroup G] [AddCommGroup P]
    (H : AddSubgroup G) (logMap : G →+ E) (embed : P →+ H) (back : H →+ P)
    (n : ℕ) (hn : 0 < n) (comp : ∀ x, embed (back x) = n • x)
    {m : ℕ} (generators : (Fin m → ℤ) →+ H) (onto : Function.Surjective generators) :
    Submodule.span L (Set.range fun u => logMap (embed u).val) =
      Submodule.span L (logMap '' (H : Set G)) := by
  letI : Finite (H ⧸ embed.range) := tower1814Cokernel embed back n hn comp generators onto
  exact tower1802Isogeny (L := L) H logMap embed

#print axioms tower1840LiftSpan
end Q484.Curve
