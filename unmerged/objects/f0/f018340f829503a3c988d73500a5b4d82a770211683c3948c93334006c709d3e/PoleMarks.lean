import Q484.HeightComplex.DyadicGeometry
namespace Q484.Height
open MarkedProjection
open scoped Classical
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)] (E : EllipticChart J)
noncomputable def hpPoleMarks (i : I) : Finset ℂ :=
  insert 0 ((Finset.univ.image (E.q i)) ∪ Finset.univ.image (fun j => -E.q i j))

theorem hpPoleOrigin (i : I) : 0 ∈ hpPoleMarks E i := Finset.mem_insert_self ..

theorem hpPoleSigns (i : I) (j : J i) :
    E.q i j ∈ hpPoleMarks E i ∧ -E.q i j ∈ hpPoleMarks E i := by
  simp only [hpPoleMarks,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
  exact ⟨Or.inr (Or.inl ⟨j,Finset.mem_univ _,rfl⟩),
    Or.inr (Or.inr ⟨j,Finset.mem_univ _,rfl⟩)⟩

theorem hpPoleCover (i : I) (u : ℂ) (hu : u ∈ hpPoleMarks E i) (hn : u ≠ 0) :
    ∃ j, u = E.q i j ∨ u = -E.q i j := by
  simp only [hpPoleMarks,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hu
  rcases hu with h | (⟨j,_,h⟩ | ⟨j,_,h⟩)
  · exact (hn h).elim
  · exact ⟨j,Or.inl h.symm⟩
  · exact ⟨j,Or.inr h.symm⟩

theorem hpPoleDistinct {G : Type*} [AddCommGroup G] (P : FW.Periods)
    (π : ℂ →+ G) (period : ∀ k, π (FW.period P k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E.q i j))) :
    ∀ i, ∀ u ∈ hpPoleMarks E i, ∀ v ∈ hpPoleMarks E i, ∀ k,
      u-v = FW.period P k → u = v := by
  intro i u hu v hv k h
  have rep (z : ℂ) (hz : z ∈ hpPoleMarks E i) :
      ∃ c : J i → ℤ, ∑ j, c j • E.q i j = z := by
    by_cases hn : z = 0
    · exact ⟨fun _ => 0,by simp [hn]⟩
    obtain ⟨j,hj|hj⟩ := hpPoleCover E i z hz hn
    · exact ⟨fun l => if l = j then 1 else 0,by simp [ite_smul,hj]⟩
    · exact ⟨fun l => if l = j then -1 else 0,by simp [ite_smul,hj]⟩
  obtain ⟨a,ha⟩ := rep u hu
  obtain ⟨b,hb⟩ := rep v hv
  have he : ∑ j, (a j-b j) • π (E.q i j) = 0 := by
    have hh := congrArg π h
    rw [period,← ha,← hb,map_sub,map_sum,map_sum] at hh
    simpa only [sub_smul,Finset.sum_sub_distrib,map_zsmul] using hh
  have hab : a = b := funext fun j => sub_eq_zero.mp
    (linearIndependent_iff'.mp (free i) Finset.univ (fun l => a l-b l) he j (Finset.mem_univ _))
  rw [← ha,← hb,hab]

#print axioms hpPoleDistinct
end Q484.Height
