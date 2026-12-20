import Q484.Height.BernardiHeightMap
namespace Q484.Height
open Filter Topology Q484.Signed
variable {G E K : Type} [AddCommGroup G] [AddCommGroup E] [Field K] [CharZero K]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]

theorem markedOrbitLocalUnique (loc : G →+ E) (q r : G →+ K)
    (eq : ∀ᶠ P in comap loc (𝓝 0), q P = r P) : q = r := by
  obtain ⟨U,hu,H⟩ := bernardi_neighborhood loc eq
  letI : (U.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc U hu
  obtain ⟨n,hn,mem⟩ := common_local_multiple (A := fun _ : Unit => G) (fun _ => U.comap loc)
  ext P
  have he := H (n • P) (mem () P)
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:K) ≠ 0) he

#print axioms markedOrbitLocalUnique
end Q484.Height
