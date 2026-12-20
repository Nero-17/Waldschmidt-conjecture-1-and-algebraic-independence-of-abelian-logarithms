import Q484.Mixed.RootsFinite

namespace Q484.Height
variable {K L C : Type} [Field K] [Field L] [Field C] [IsAlgClosed L]

theorem untwist_root (ι : L →+* C) (d : ℕ) (hd : 0 < d) (ω : C) (hω : ω ^ d = 1) :
    ∃ u : Lˣ, u ^ d = 1 ∧ ι (u : L) = ω := by
  let : Algebra L C := ι.toAlgebra
  have h : IsIntegral L ω := IsIntegral.of_pow hd (by rw [hω]; exact isIntegral_one)
  have hm : ω ∈ algebraicClosure L C := mem_algebraicClosure_iff.mpr h.isAlgebraic
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure L C)] at hm
  obtain ⟨z,hz⟩ := hm
  change ι z = ω at hz
  have he : z ^ d = 1 := ι.injective (by rw [map_pow,hz,hω,map_one])
  have hn : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne'] at he
    exact zero_ne_one he
  exact ⟨Units.mk0 z hn,Units.ext (by simpa using he),hz⟩

variable [Algebra K L] [Algebra.IsAlgebraic K L]

theorem untwist_roots {I : Type*} (ι : L →+* C) (d : ℕ) (hd : 0 < d)
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (ω : I → C) (hω : ∀ i, ω i ^ d = 1) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ Normal K F ∧ ground ≤ F ∧
      ∃ u : I → Fˣ, ∀ i, u i ^ d = 1 ∧ ι (algebraMap F L (u i : F)) = ω i := by
  obtain ⟨F,hfin,hn,hg,_,roots⟩ :=
    Q484.Mixed.exists_normal_roots K (fun _ : Unit => (1 : Lˣ)) d hd ground
  refine ⟨F,hfin,hn,hg,?_⟩
  have lift (i : I) : ∃ v : Fˣ, v ^ d = 1 ∧ ι (algebraMap F L (v : F)) = ω i := by
    obtain ⟨z,hz,he⟩ := untwist_root ι d hd (ω i) (hω i)
    obtain ⟨v,hv⟩ := roots z hz
    have e : algebraMap F L (v : F) = (z : L) := congrArg Units.val hv
    refine ⟨v,Units.ext ?_,(congrArg ι e).trans he⟩
    apply (algebraMap F L).injective
    change algebraMap F L ((v : F) ^ d) = algebraMap F L 1
    rw [map_pow,e,map_one]
    exact congrArg Units.val hz
  choose u hu using lift
  exact ⟨u,hu⟩

end Q484.Height
