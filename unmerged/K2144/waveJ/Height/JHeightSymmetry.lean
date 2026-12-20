import RegulatorPolarGram

namespace Q484.Height

variable {p : ℕ} [Fact p.Prime] {I G : Type} [AddCommGroup G]

noncomputable def regulatorPolarTable (L : Type) [Field L] [Algebra ℚ_[p] L]
    (P : I → G) (h : G → ℚ_[p]) : Sym2 I → L :=
  Sym2.lift ⟨fun i j => algebraMap ℚ_[p] L (heightPolar h (P i) (P j)), by
    intro i j
    exact congrArg (algebraMap ℚ_[p] L) (show heightPolar h (P i) (P j) =
      heightPolar h (P j) (P i) from by
      unfold heightPolar
      rw [add_comm (P i) (P j)]
      ring)⟩

theorem regulatorPolarTable_apply (L : Type) [Field L] [Algebra ℚ_[p] L]
    (P : I → G) (h : G → ℚ_[p]) (i j : I) :
    regulatorPolarTable L P h s(i,j) =
      algebraMap ℚ_[p] L (heightPolar h (P i) (P j)) := rfl

#print axioms regulatorPolarTable_apply
end Q484.Height
