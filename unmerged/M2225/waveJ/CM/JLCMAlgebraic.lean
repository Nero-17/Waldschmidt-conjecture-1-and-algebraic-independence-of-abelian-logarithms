import JLCMTors
import JLCMMilne

namespace Q484.JointCrystal

/-- The algebraic extension needs no group section. The local section
is used only for the labels on the other side of the embedding. -/
theorem cm_full_algebraic_descent (F : Type*) [Field F] [CharZero F]
    {V G K B S T : Type*} [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup K] [AddCommGroup B] [Finite S] [Finite T]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ι : K →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k : K, ι k = g)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val)
    (kernelLabel : {x : K // n • x = 0} ≃ S)
    (baseLabel : {x : B // n • x = 0} ≃ T)
    (L : Type*) [Field L] [CharZero L]
    {E D A C : Type*} [AddCommGroup E] [AddCommGroup D]
    [AddCommGroup A] [AddCommGroup C]
    (r : E →+ D) (surj : Function.Surjective r) [Module L r.ker]
    (i : A →+ D) (q : D →+ C) (hi : Function.Injective i)
    (hq : Function.Surjective q)
    (ker : ∀ d : D, q d = 0 ↔ ∃ a : A, i a = d)
    (ha : Function.Surjective (fun a : A => n • a))
    (hc : Function.Surjective (fun c : C => n • c))
    (torus : {a : A // n • a = 0} ≃ S)
    (base : {c : C // n • c = 0} ≃ T)
    (j : E →+ V) (embedding : Function.Injective j)
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y := by
  have div : Function.Surjective (fun z : E => n • z) := by
    intro z
    obtain ⟨d, hd⟩ := nsmul_surjective_of_exact_extension n i q hq ker ha hc (r z)
    obtain ⟨w, ⟨_, hw⟩, _⟩ := unique_vector_division_lift L r surj n hn z d hd
    exact ⟨w, hw⟩
  let labels := (vectorTorsionEquiv L r surj n hn).trans
    ((cm_torsion_product_of_divisible n i q hi ker hq ha).trans
      (Equiv.prodCongr torus base))
  exact full_division_fiber F p onto n hn ι π inj exactness s split
    kernelLabel baseLabel j embedding labels div x y hy

end Q484.JointCrystal
