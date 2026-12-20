import JKFullFiber

namespace Q484.JointCrystal

/-- Lift a division point in the quotient and correct its error in the kernel. -/
theorem nsmul_surjective_of_exact_extension
    {A E C : Type*} [AddCommGroup A] [AddCommGroup E] [AddCommGroup C]
    (n : ℕ) (i : A →+ E) (q : E →+ C) (hq : Function.Surjective q)
    (exactness : ∀ e : E, q e = 0 ↔ ∃ a : A, i a = e)
    (ha : Function.Surjective (fun a : A => n • a))
    (hc : Function.Surjective (fun c : C => n • c)) :
    Function.Surjective (fun e : E => n • e) := by
  intro x
  obtain ⟨c, h⟩ := hc (q x)
  change n • c = q x at h
  obtain ⟨y, hy⟩ := hq c
  obtain ⟨a, he⟩ := (exactness (x - n • y)).mp (by
    rw [map_sub, map_nsmul, hy, h, sub_self])
  obtain ⟨b, hb⟩ := ha a
  change n • b = a at hb
  refine ⟨i b + y, ?_⟩
  change n • (i b + y) = x
  rw [smul_add, ← map_nsmul, hb, he, sub_add_cancel]

theorem full_division_fiber_of_exact_extension (F : Type*) [Field F] [CharZero F]
    {E V G K B S T A C : Type*} [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup E] [AddCommGroup K] [AddCommGroup B] [Finite S] [Finite T]
    [AddCommGroup A] [AddCommGroup C]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ι : K →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k : K, ι k = g)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val)
    (kernelLabel : {x : K // n • x = 0} ≃ S)
    (baseLabel : {x : B // n • x = 0} ≃ T)
    (j : E →+ V) (embedding : Function.Injective j)
    (algebraicLabel : {x : E // n • x = 0} ≃ S × T)
    (i : A →+ E) (q : E →+ C) (hq : Function.Surjective q)
    (algebraicExact : ∀ e : E, q e = 0 ↔ ∃ a : A, i a = e)
    (ha : Function.Surjective (fun a : A => n • a))
    (hc : Function.Surjective (fun c : C => n • c))
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y :=
  full_division_fiber F p onto n hn ι π inj exactness s split kernelLabel baseLabel
    j embedding algebraicLabel
    (nsmul_surjective_of_exact_extension n i q hq algebraicExact ha hc) x y hy

end Q484.JointCrystal
