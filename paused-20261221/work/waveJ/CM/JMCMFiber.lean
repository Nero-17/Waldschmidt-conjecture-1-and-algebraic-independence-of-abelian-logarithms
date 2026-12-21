import JMCMProduct
import JLCMTorusFiber
import JLCMAlgebraic
import JLCMModel
import JLCMRoots

namespace Q484.JointCrystal

theorem cm_full_torus_fiber_of_regular_products (F L : Type*) [Field F] [CharZero F]
    [Field L] [CharZero L] [IsAlgClosed L] (σ : L →+* F)
    {I V G B : Type*} [Finite I] [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup B] 
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ζ : Lˣ) (hζ : IsPrimitiveRoot (ζ : L) n)
    (ι : (I → Additive Fˣ) →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k, ι k = g)
    (hn2 : 2 ≤ n)
    (c : G → I → Fˣ)
    (act : ∀ t g i, π g ≠ 0 → c (ι t + g) i = (t i).toMul * c g i)
    (lift : localTorsion n B → G)
    (proj : ∀ b, b ≠ 0 → π (lift b) = b.val)
    (products : ∀ b d, b ≠ 0 → d ≠ 0 → b + d ≠ 0 →
      ∀ i, c (lift (b+d)) i = c (lift b + lift d) i)
    (label : localTorsion n B ≃ (ZMod n × ZMod n))

    {E D C : Type*} [AddCommGroup E] [AddCommGroup D] [AddCommGroup C]
    (r : E →+ D) (surj : Function.Surjective r) [Module L r.ker]
    (i : (I → Additive Lˣ) →+ D) (q : D →+ C) (hi : Function.Injective i)
    (hq : Function.Surjective q)
    (ker : ∀ d : D, q d = 0 ↔ ∃ a, i a = d)
    (hc : Function.Surjective (fun c : C => n • c))
    (base : {c : C // n • c = 0} ≃ (ZMod n × ZMod n))
    (j : E →+ V) (embedding : Function.Injective j)
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, split, _⟩ :=
    cm_section_from_torus_coordinates n hn2 label ι π exactness c act lift proj products
  exact cm_full_torus_fiber F L σ p onto n hn ζ hζ ι π inj exactness s split
    label r surj i q hi hq ker hc base j embedding x y hy

end Q484.JointCrystal
