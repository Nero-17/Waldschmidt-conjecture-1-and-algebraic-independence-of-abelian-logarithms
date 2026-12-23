import Q484.Height.Heisenberg

namespace Q484.Height
open Q484.Crystal
variable {I G K : Type} [LinearOrder I] [Fintype I] [Group G] [Field K]

/-- Each coordinate can be changed by one commutator of the given lifts.
The diagonal uses 2*n and the off-diagonal uses n in markBracket_single. -/
theorem n18_center_single (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2:K) ≠ 0)
    (ρ : G →* Equiv.Perm (Col I (PairIndex I) → K))
    (lifts : ∀ u : I → K × K, ∃ (g : G) (c : PairIndex I → K),
      ∀ x, ρ g x = heisenberg e n u c x)
    (p : PairIndex I) (a : K) :
    ∃ g h : G, ∀ y, ρ ((g*h)*(h*g)⁻¹) y =
      heisenberg e n 0 (fun q => if q = p then a else 0) y := by
  obtain ⟨u,w,hw⟩ := markBracket_single e n he hn ht p.val.1 p.val.2 p.property a
  have eq : (fun q : PairIndex I => if q = p then a else 0) =
      (fun q => markBracket e n u w q.val) := by
    funext q
    change (if q = p then a else 0) = markBracket e n u w (q.val.1,q.val.2)
    rw [hw _ _ q.property]
    simp only [Subtype.ext_iff, Prod.ext_iff]
  rw [eq]
  obtain ⟨g,c,hg⟩ := lifts u
  obtain ⟨h,d,hh⟩ := lifts w
  refine ⟨g,h,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := (ρ (h*g)).surjective y
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right,
    map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hg,hh,hh,hg]
  funext j
  cases j <;> simp [heisenberg,rawMarkAction,markBracket,markDet] <;> ring

theorem n18_center (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2:K) ≠ 0)
    (ρ : G →* Equiv.Perm (Col I (PairIndex I) → K))
    (lifts : ∀ u : I → K × K, ∃ (g : G) (c : PairIndex I → K),
      ∀ x, ρ g x = heisenberg e n u c x)
    (c : PairIndex I → K) :
    ∃ g : G, ∀ x, ρ g x = heisenberg e n 0 c x :=
  heisenberg_full e n he hn ht ρ lifts 0 c

end Q484.Height
