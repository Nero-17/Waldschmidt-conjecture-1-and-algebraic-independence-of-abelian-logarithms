import Q484.Height.PullbackSection

namespace Q484.Height
variable {A H M : Type*} [AddCommGroup A] [AddCommGroup H] [AddCommGroup M]
  (N : ℕ) (π : H →+ A) (i : M →+ H)

def pullDiagonal : H →+ nPullback N π where
  toFun x := ⟨(π x, N • x), (map_nsmul π N x).symm⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero π) (smul_zero N))
  map_add' x y := Subtype.ext (Prod.ext (map_add π x y) (smul_add N x y))

theorem pullDiagonal_surjective (hp : Function.Surjective π)
    (hex : ∀ x, π x = 0 ↔ ∃ m, i m = x) (div : ∀ m : M, ∃ z, N • z = m) :
    Function.Surjective (pullDiagonal N π) := by
  intro y
  obtain ⟨x, hx⟩ := hp y.val.1
  have hy : N • y.val.1 = π y.val.2 := y.property
  obtain ⟨m, hm⟩ := (hex (y.val.2 - N • x)).mp (by
    rw [map_sub, map_nsmul, hx, hy, sub_self])
  obtain ⟨z, hz⟩ := div m
  refine ⟨x + i z, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change π (x + i z) = y.val.1
    rw [map_add, hx, (hex _).mpr ⟨z, rfl⟩, add_zero]
  · change N • (x + i z) = y.val.2
    rw [smul_add, ← map_nsmul, hz, hm, add_comm, sub_add_cancel]

theorem pullDiagonal_exact (hi : Function.Injective i)
    (hex : ∀ x, π x = 0 ↔ ∃ m, i m = x) (x : H) :
    pullDiagonal N π x = 0 ↔ ∃ m : killedBy N M, i m.val = x := by
  constructor
  · intro hx
    have hπ : π x = 0 := congrArg (fun y : nPullback N π => y.val.1) hx
    have hn : N • x = 0 := congrArg (fun y : nPullback N π => y.val.2) hx
    obtain ⟨m, hm⟩ := (hex x).mp hπ
    refine ⟨⟨m, ?_⟩, hm⟩
    change N • m = 0
    apply hi
    rw [map_nsmul, hm, hn, map_zero]
  · rintro ⟨m, rfl⟩
    refine Subtype.ext (Prod.ext ((hex _).mpr ⟨m.val, rfl⟩) ?_)
    change N • i m.val = 0
    rw [← map_nsmul, show N • m.val = 0 from m.property, map_zero]

theorem pullDiagonal_ker (hi : Function.Injective i)
    (hex : ∀ x, π x = 0 ↔ ∃ m, i m = x) :
    (pullDiagonal N π).ker = (killedBy N M).map i := by
  ext x
  rw [AddMonoidHom.mem_ker, pullDiagonal_exact N π i hi hex]
  exact ⟨fun ⟨m, h⟩ => ⟨m.val, m.property, h⟩, fun ⟨m, hm, h⟩ => ⟨⟨m, hm⟩, h⟩⟩

end Q484.Height
