import Q484.HeightFull.VectorArchPeriods
namespace Q484.JointCrystal
open Q484.HeightFull

theorem entry75OrientedPeriods (pp : PeriodPair) :
    ∃ Λ : ℤ × ℤ →+ ℂ, Function.Injective Λ ∧ Set.range Λ = (pp.lattice : Set ℂ) ∧
      0 < (Λ (1,0) / Λ (0,1)).im := by
  obtain ⟨a,b,hi⟩ := pp
  let L : PeriodPair := ⟨a,b,hi⟩
  let Λ := vectorLatticeMap a b
  have hinj : Function.Injective Λ := vectorLatticeMap_injective a b hi
  have ran : Set.range Λ = (L.lattice : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      exact L.mem_lattice.mpr ⟨k.1,k.2,rfl⟩
    · intro h
      obtain ⟨m,n,he⟩ := L.mem_lattice.mp h
      exact ⟨(m,n),he⟩
  have nz : (a/b).im ≠ 0 := by
    intro he
    have hb : b ≠ 0 := by simpa using hi.ne_zero 1
    have ha : ((a/b).re : ℂ)*b = a := by
      have hh : ((a/b).re : ℂ) = a/b := by
        apply Complex.ext <;> simp [he]
      rw [hh,div_mul_cancel₀ _ hb]
    have hh := Fintype.linearIndependent_iff.mp hi ![1,-(a/b).re] (by
      simp [Fin.sum_univ_two,Complex.real_smul,ha]) 0
    simpa using hh
  rcases lt_or_gt_of_ne nz with hn|hp
  · let r : ℤ × ℤ →+ ℤ × ℤ :=
      { toFun := fun k => (-k.1,k.2)
        map_zero' := by simp
        map_add' := by intros; ext <;> simp [add_comm] }
    have hr : Function.Involutive r := by intro k; simp [r]
    refine ⟨Λ.comp r,hinj.comp hr.injective,?_,?_⟩
    · change Set.range (Λ ∘ r) = _
      rw [Set.range_comp,hr.surjective.range_eq,Set.image_univ]
      exact ran
    · simpa [Λ,r,vectorLatticeMap,neg_div] using hn
  · exact ⟨Λ,hinj,ran,by simpa [Λ,vectorLatticeMap] using hp⟩

#print axioms entry75OrientedPeriods
end Q484.JointCrystal
