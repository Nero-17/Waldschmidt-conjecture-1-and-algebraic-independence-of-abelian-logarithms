import JLCMAlgebraic
import JLCMModel
import JLCMRoots

namespace Q484.JointCrystal

theorem cm_full_torus_fiber (F L : Type*) [Field F] [CharZero F]
    [Field L] [CharZero L] [IsAlgClosed L] (σ : L →+* F)
    {I V G B T : Type*} [Finite I] [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup B] [Finite T]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ζ : Lˣ) (hζ : IsPrimitiveRoot (ζ : L) n)
    (ι : (I → Additive Fˣ) →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k, ι k = g)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val)
    (baseLabel : {x : B // n • x = 0} ≃ T)
    {E D C : Type*} [AddCommGroup E] [AddCommGroup D] [AddCommGroup C]
    (r : E →+ D) (surj : Function.Surjective r) [Module L r.ker]
    (i : (I → Additive Lˣ) →+ D) (q : D →+ C) (hi : Function.Injective i)
    (hq : Function.Surjective q)
    (ker : ∀ d : D, q d = 0 ↔ ∃ a, i a = d)
    (hc : Function.Surjective (fun c : C => n • c))
    (base : {c : C // n • c = 0} ≃ T)
    (j : E →+ V) (embedding : Function.Injective j)
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨e, _⟩ := cm_torus_labels_base_change σ ζ hζ I
  exact cm_full_algebraic_descent F p onto n hn ι π inj exactness s split
    (cm_torus_torsion_labels I F n) baseLabel L r surj i q hi hq ker
    (cm_torus_nsmul_surjective n hn) hc
    (e.trans (cm_torus_torsion_labels I F n)) base j embedding x y hy

end Q484.JointCrystal
