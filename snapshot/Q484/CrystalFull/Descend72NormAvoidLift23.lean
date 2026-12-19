import Q484.CrystalFull.Descend72NormAvoidN7
namespace Q484.CrystalFull

theorem descend72NormAvoidLift23
    {R k K G : Type*} [CommRing R] [Field k] [Infinite k]
    [Field K] [AddGroup G]
    (s : R →+* k) (hs : Function.Surjective s)
    (j : R →+* K) (hj : Function.Injective j)
    (H : AddSubgroup G) [Finite H] (Y Z : G → R)
    (atInfinity : ∀ p ∈ H, s (Z p) = 0 → s (Y p) ≠ 0) :
    ∃ b : R, ∀ p ∈ H, ∀ q ∈ H,
      s (Y (p + q)) + s b * s (Z (p + q)) ≠ 0 ∧
      j (Y (p + q)) + j b * j (Z (p + q)) ≠ 0 := by
  obtain ⟨c, hc⟩ := descend72NormAvoidKernelN7 H
    (fun p => s (Y p)) (fun p => s (Z p)) atInfinity
  obtain ⟨b, hb⟩ := hs c
  refine ⟨b, ?_⟩
  intro p hp q hq
  have h : s (Y (p + q)) + s b * s (Z (p + q)) ≠ 0 := by
    rw [hb]
    exact hc p hp q hq
  refine ⟨h, ?_⟩
  intro hz
  have he : Y (p + q) + b * Z (p + q) = 0 := by
    apply hj
    rw [map_add, map_mul, map_zero]
    exact hz
  apply h
  rw [← map_mul, ← map_add, he, map_zero]

#print axioms descend72NormAvoidLift23
end Q484.CrystalFull
